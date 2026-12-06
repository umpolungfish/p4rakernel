#!/usr/bin/env python3
"""Factor semiprimes with the Lean certificate from Imscribing/SemiprimeOrbit.

The Python side only drives the compiled Lean entry point
Imscribing.SemiprimeOrbitCLI, which imports Imscribing.SemiprimeOrbit and runs
MathematicalGarden.P4raFactorizer.factorStandalone. Every emitted pair is
produced by the Lean kernel-checked FactorCert path, and the product is checked
again here before the result is returned.

Usage:
  python semiprime_orbit_factor.py 91
  python semiprime_orbit_factor.py 1000003 96 256
  python semiprime_orbit_factor.py 91 --json
"""

from __future__ import annotations

import argparse
import json
import resource
import subprocess
import sys
from pathlib import Path
from typing import Optional, Tuple

STACK_LIMIT = 512 * 1024 * 1024


def _raise_stack() -> None:
    """Give the recursive Lean driver enough stack for long orbits."""
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    wanted = STACK_LIMIT if hard == resource.RLIM_INFINITY else min(STACK_LIMIT, hard)
    if soft < wanted:
        resource.setrlimit(resource.RLIMIT_STACK, (wanted, hard))

PROJECT_ROOT = Path(__file__).resolve().parent
LEAN_BINARY = PROJECT_ROOT / ".lake" / "build" / "bin" / "semiprime_orbit"
RUST_BINARY = PROJECT_ROOT.parent.parent / "G-mOMonadOS" / "target" / "x86_64-unknown-linux-gnu" / "release" / "g-momonados"


def ensure_binary() -> Path:
    """Build the Lean executable once if it is not present."""
    if not LEAN_BINARY.is_file():
        subprocess.run(
            ["lake", "build", "semiprime_orbit"],
            cwd=PROJECT_ROOT,
            check=True,
        )
    if not LEAN_BINARY.is_file():
        raise FileNotFoundError(f"Lean factorizer executable missing: {LEAN_BINARY}")
    return LEAN_BINARY


def ensure_rust_binary() -> Path:
    """Build the native Rust g-momonados executable if not present."""
    if not RUST_BINARY.is_file():
        subprocess.run(
            ["cargo", "build", "--release", "--bin", "g-momonados"],
            cwd=PROJECT_ROOT / ".." / "G-mOMonadOS",
            check=True,
        )
    if not RUST_BINARY.is_file():
        raise FileNotFoundError(f"Rust g-momonados executable missing: {RUST_BINARY}")
    return RUST_BINARY


def factor(
    n: int,
    max_rounds: Optional[int] = None,
    batch_size: Optional[int] = None,
    timeout: Optional[float] = None,
    build: bool = True,
    use_y: bool = False,
    use_rust: bool = False,
) -> Optional[Tuple[int, int]]:
    """Return (p, q) with p * q == n, or None when no divisor found.

    Three backends:
      - use_rust=True: native g-momonados (y_divisor)
      - use_y=True: Lean certified Y-membrane clock (factorWithYMembrane)
      - default: Lean parity fallback (factorStandalone)

    max_rounds and batch_size apply to Lean paths only.
    """
    if n < 4:
        raise ValueError("n must be at least 4")

    if use_rust:
        exe = ensure_rust_binary() if build else RUST_BINARY
        args = [str(exe), "y_divisor", "factor", str(n)]
        if max_rounds is not None:
            # Rust y_divisor doesn't take max_rounds/batch_size
            pass
        if batch_size is not None:
            pass
    else:
        exe = ensure_binary() if build else LEAN_BINARY
        args = [str(exe)]
        if use_y:
            args.append("y")
        args.append(str(n))
        if max_rounds is not None:
            args.append(str(max_rounds))
        if batch_size is not None:
            if max_rounds is None:
                raise ValueError("batch_size requires max_rounds")
            args.append(str(batch_size))

    proc = subprocess.run(
        args,
        cwd=PROJECT_ROOT if not use_rust else (PROJECT_ROOT.parent.parent / "G-mOMonadOS"),
        capture_output=True,
        text=True,
        timeout=timeout,
        preexec_fn=_raise_stack,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Factorizer exited {proc.returncode}: {proc.stderr.strip()}"
        )

    out = proc.stdout.strip()
    if out == "none" or out == "":
        return None

    if use_rust:
        # Parse Rust output: "factor=7 cofactor=13 product=91 ..."
        import re
        m = re.search(r'factor=(\d+)\s+cofactor=(\d+)', out)
        if not m:
            raise RuntimeError(f"unexpected Rust output: {out!r}")
        p, q = int(m.group(1)), int(m.group(2))
    else:
        fields = out.split()
        if len(fields) != 2:
            raise RuntimeError(f"unexpected Lean output: {out!r}")
        p, q = int(fields[0]), int(fields[1])

    if p * q != n:
        raise RuntimeError(f"invalid product: {p} * {q} != {n}")
    if not (1 < p < n and 1 < q < n):
        raise RuntimeError(f"trivial factor pair: {p}, {q}")
    return p, q


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="semiprime to factor")
    parser.add_argument("max_rounds", type=int, nargs="?", default=None)
    parser.add_argument("batch_size", type=int, nargs="?", default=None)
    parser.add_argument("--timeout", type=float, default=None)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--no-build", action="store_true")
    parser.add_argument("--y", action="store_true", help="use the certified Y-membrane clock")
    parser.add_argument("--rust", action="store_true", help="use the native Rust g-momonados (y_divisor)")
    opts = parser.parse_args()

    try:
        result = factor(
            opts.n,
            opts.max_rounds,
            opts.batch_size,
            timeout=opts.timeout,
            build=not opts.no_build,
            use_y=opts.y,
            use_rust=opts.rust,
        )
    except (RuntimeError, ValueError, subprocess.SubprocessError, FileNotFoundError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)

    if opts.json:
        if result is None:
            print(json.dumps({"n": opts.n, "factors": None}))
        else:
            p, q = result
            print(json.dumps({"n": opts.n, "p": p, "q": q, "product": p * q}))
    elif result is None:
        print("none")
    else:
        p, q = result
        print(f"{opts.n} = {p} * {q}")


if __name__ == "__main__":
    main()
