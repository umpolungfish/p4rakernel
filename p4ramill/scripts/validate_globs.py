#!/usr/bin/env python3
"""Cross-check lakefile.toml Imscribing globs against the tree on disk.
Orphans = glob with no file/subtree; un-globbed = lean file with no glob.
Quarantined by decision: Imscribing/Ob3ects (not listed, not built)."""
import os, re, sys
ROOT = 'Imscribing'
txt = open('lakefile.toml').read()
i = txt.index('name = "Imscribing"')
block = txt[i:txt.index(']', i)]
globs = re.findall(r'"(Imscribing[A-Za-z0-9_.]*)"', block)
files = set()
for dp, dn, fs in os.walk(ROOT):
    dn[:] = [d for d in dn if d not in ('.lake', 'Ob3ects')]
    for f in fs:
        if f.endswith('.lean'):
            files.add('Imscribing.' + os.path.relpath(os.path.join(dp, f), ROOT)[:-4].replace('/', '.'))
def covered(g): return any(m == g or m.startswith(g + '.') for m in files)
orphans = [g for g in globs if g != 'Imscribing' and not covered(g)]
unglobbed = sorted(m for m in files if m != 'Imscribing' and not any(m == g or m.startswith(g + '.') for g in globs))
print(f"globs: {len(globs)} | lean files on disk (excl Ob3ects): {len(files)}")
print(f"orphans: {len(orphans)}")
for o in orphans[:20]: print('  ORPHAN', o)
print(f"unglobbed: {len(unglobbed)}")
for u in unglobbed[:20]: print('  UNGLOBBED', u)
sys.exit(1 if (orphans or unglobbed) else 0)
