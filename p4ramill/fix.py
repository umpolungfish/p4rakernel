#!/usr/bin/env python3
"""
fix_immediately.py

1. Restores IGMorphism.lean and IGFunctor.lean from their latest clean backups.
2. Cleans orphaned docstrings in BSD_Defs.lean.
3. Ensures lakefile.toml includes BSD_Defs.
4. Runs `lake build Imscribing.Millennium.BSD_Defs Imscribing.AuditBSD`.
"""

from __future__ import annotations
import pathlib
import re
import shutil
import subprocess
import sys

root = pathlib.Path(".").resolve()
backup_base = root / ".audit_patch_backups"

def restore_latest_backup(rel: pathlib.Path) -> bool:
    target = root / rel
    candidates = sorted(backup_base.glob(f"*/{rel}"))
    if not candidates:
        print(f"[warn] No backup found for {rel}", file=sys.stderr)
        return False
    latest = candidates[-1]
    shutil.copy2(latest, target)
    print(f"[restored] {rel} <= {latest}")
    return True

# 1. Restore IGMorphism.lean and IGFunctor.lean
restore_latest_backup(pathlib.Path("Imscribing/IGMorphism.lean"))
restore_latest_backup(pathlib.Path("Imscribing/IGFunctor.lean"))

# Also restore BSD_Resolution.lean to eliminate any syntax or type artifacts
restore_latest_backup(pathlib.Path("Imscribing/Millennium/BSD_Resolution.lean"))

# 2. Fix BSD_Defs.lean: strip any orphaned docstrings preceding another docstring or section marker
defs_path = root / "Imscribing/Millennium/BSD_Defs.lean"
if defs_path.exists():
    text = defs_path.read_text(encoding="utf-8")
    
    # Strip orphaned docstrings followed by another docstring or whitespace/section
    # (these were left behind when axioms were deleted)
    orphan_rx = re.compile(r"/--[\s\S]*?-\/\s*(?=(?:\/--|--|section|namespace|\Z))")
    # Apply repeatedly until no consecutive docstrings remain
    prev = ""
    while prev != text:
        prev = text
        text = orphan_rx.sub("", text)
    
    # Ensure no `axiom ` remains
    text = re.sub(r"(?m)^\s*axiom\s+.*$\n?", "", text)
    
    defs_path.write_text(text, encoding="utf-8")
    print("[cleaned]  Imscribing/Millennium/BSD_Defs.lean")

# 3. Ensure lakefile.toml declares BSD_Defs in globs
lake_path = root / "lakefile.toml"
lake_text = lake_path.read_text(encoding="utf-8")
if '"Imscribing.Millennium.BSD_Defs"' not in lake_text:
    lake_text = lake_text.replace(
        '"Imscribing.Millennium.BSD",',
        '"Imscribing.Millennium.BSD_Defs",\n  "Imscribing.Millennium.BSD",',
        1
    )
    lake_path.write_text(lake_text, encoding="utf-8")
    print("[updated]  lakefile.toml (declared BSD_Defs)")

# 4. Run build
print("\n[building] lake build Imscribing.Millennium.BSD_Defs Imscribing.AuditBSD ...")
res = subprocess.run(["lake", "build", "Imscribing.Millennium.BSD_Defs", "Imscribing.AuditBSD"], cwd=root)
sys.exit(res.returncode)