#!/usr/bin/env python3
"""
restore_and_build.py — One-shot immediate fix and kernel build.
"""

from __future__ import annotations
import pathlib
import re
import shutil
import subprocess
import sys

root = pathlib.Path(".").resolve()
backup_base = root / ".audit_patch_backups"

# 1. Restore IGMorphism.lean and IGFunctor.lean from the earliest clean backup
def restore_earliest(rel: str) -> None:
    target = root / rel
    candidates = sorted(backup_base.glob(f"*/{rel}"))
    if candidates:
        shutil.copy2(candidates[0], target)
        print(f"[restored] {rel} (from {candidates[0]})")
    else:
        print(f"[warn] No backup found for {rel}", file=sys.stderr)

restore_earliest("Imscribing/IGMorphism.lean")
restore_earliest("Imscribing/IGFunctor.lean")

# 2. Re-point TrilatticeBSDLeadingTerm.lean and BSD_Resolution.lean to BSD
for rel in [
    "Imscribing/Millennium/TrilatticeBSDLeadingTerm.lean",
    "Imscribing/Millennium/BSD_Resolution.lean",
]:
    p = root / rel
    if p.exists():
        t = p.read_text(encoding="utf-8")
        t = re.sub(r"(?m)^([ \t]*import[ \t]+Imscribing\.Millennium\.BSD)_Defs\b", r"\1", t)
        p.write_text(t, encoding="utf-8")
        print(f"[re-pointed] {rel} => import Imscribing.Millennium.BSD")

# 3. Clean lakefile.toml: remove BSD_Defs from globs
lake_path = root / "lakefile.toml"
if lake_path.exists():
    lt = lake_path.read_text(encoding="utf-8")
    lt_new = re.sub(r'[ \t]*"Imscribing\.Millennium\.BSD_Defs",\n?', '', lt)
    if lt_new != lt:
        lake_path.write_text(lt_new, encoding="utf-8")
        print("[cleaned] lakefile.toml (removed BSD_Defs)")

# 4. Remove BSD_Defs.lean if it exists
defs_path = root / "Imscribing/Millennium/BSD_Defs.lean"
if defs_path.exists():
    defs_path.unlink()
    print("[removed] Imscribing/Millennium/BSD_Defs.lean")

# 5. Restore full original Imscribing/Millennium/BSD.lean from earliest backup
bsd_candidates = sorted(backup_base.glob("*/Imscribing/Millennium/BSD.lean"))
bsd_target = root / "Imscribing/Millennium/BSD.lean"
if bsd_candidates:
    shutil.copy2(bsd_candidates[0], bsd_target)
    print(f"[restored] Imscribing/Millennium/BSD.lean (from {bsd_candidates[0]})")
else:
    print("[warn] No backup for BSD.lean found; please check backup dir", file=sys.stderr)

# 6. Run lake build Imscribing.AuditBSD
print("\n[building] lake build Imscribing.AuditBSD ...")
res = subprocess.run(["lake", "build", "Imscribing.AuditBSD"], cwd=root)
sys.exit(res.returncode)