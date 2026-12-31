#!/usr/bin/env python3
"""Patch deterministic_folder.py with sidechain, stereochemistry, helix, turn, PDB, and IMASM fixes."""

from __future__ import annotations

import argparse
from pathlib import Path


def replace_once(text: str, old: str, new: str, label: str) -> str:
    count = text.count(old)
    if count != 1:
        raise RuntimeError(f"Patch anchor '{label}' matched {count} times (expected 1).")
    return text.replace(old, new, 1)


def apply_all_patches(src: str) -> str:
    # 1. Add typing import for runtime type-hint verification in self-test
    src = replace_once(
        src,
        "import time\n",
        "import time\nimport typing\n",
        "import typing",
    )

    # 2. Tighten H-bond count threshold proportionally to -2.55 prefactor
    src = replace_once(
        src,
        """        for don, e in pairs[:2]:
            total += e
            kept_list.append((acc, don, e))
            if e <= -0.65:
                count += 1""",
        """        for don, e in pairs[:2]:
            total += e
            kept_list.append((acc, don, e))
            if e <= -0.80:
                count += 1""",
        "hbond saturation threshold",
    )

    # 3. Fix degrees->radians, L-THR (2S,3R) / L-ILE (2S,3S) chirality, Residue3D -> ResidueCoords,
    #    and full-chain sidechain clash checks
    src = replace_once(
        src,
        """def build_sidechain_atoms(
    aa3: str,
    n_pos: Vec3,
    ca_pos: Vec3,
    c_pos: Vec3,
    cb_pos: Optional[Vec3],
    chi: Tuple[float, ...],
) -> Dict[str, Vec3]:
    if aa3 == "GLY" or cb_pos is None:
        return {}
    if aa3 == "ALA":
        return {"CB": cb_pos}

    atoms: Dict[str, Vec3] = {"CB": cb_pos}

    if aa3 == "VAL":
        ch1 = chi[0] if chi else -60.0
        cg1 = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1)
        cg2 = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1 + 122.0)
        atoms["CG1"], atoms["CG2"] = cg1, cg2

    elif aa3 == "LEU":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.530, 110.0, ch1)
        cd1 = nerf_place(ca_pos, cb_pos, cg, 1.525, 110.5, ch2)
        cd2 = nerf_place(ca_pos, cb_pos, cg, 1.525, 110.5, ch2 + 122.0)
        atoms["CG"], atoms["CD1"], atoms["CD2"] = cg, cd1, cd2

    elif aa3 == "ILE":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 120.0
        cg1 = nerf_place(n_pos, ca_pos, cb_pos, 1.530, 110.5, ch1)
        cg2 = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1 + 122.0)
        cd1 = nerf_place(ca_pos, cb_pos, cg1, 1.525, 111.0, ch2)
        atoms["CG1"], atoms["CG2"], atoms["CD1"] = cg1, cg2, cd1

    elif aa3 == "SER":
        ch1 = chi[0] if chi else -60.0
        atoms["OG"] = nerf_place(n_pos, ca_pos, cb_pos, 1.417, 110.5, ch1)

    elif aa3 == "THR":
        ch1 = chi[0] if chi else -60.0
        atoms["OG1"] = nerf_place(n_pos, ca_pos, cb_pos, 1.417, 109.5, ch1)
        atoms["CG2"] = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1 + 122.0)

    elif aa3 == "CYS":
        ch1 = chi[0] if chi else -60.0
        atoms["SG"] = nerf_place(n_pos, ca_pos, cb_pos, 1.810, 114.4, ch1)

    elif aa3 == "MET":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        sd = nerf_place(ca_pos, cb_pos, cg, 1.805, 112.5, ch2)
        ce = nerf_place(cb_pos, cg, sd, 1.790, 101.0, ch3)
        atoms["CG"], atoms["SD"], atoms["CE"] = cg, sd, ce

    elif aa3 == "PRO":
        ch1 = chi[0] if chi else 30.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.500, 104.0, ch1)
        cd = nerf_place(ca_pos, cb_pos, cg, 1.500, 104.0, -ch1)
        atoms["CG"], atoms["CD"] = cg, cd

    elif aa3 in ("ASP", "ASN"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 30.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.515, 112.5, ch1)
        o1 = nerf_place(ca_pos, cb_pos, cg, 1.250, 120.0, ch2)
        o2_nm = "OD2" if aa3 == "ASP" else "ND2"
        o2_len = 1.250 if aa3 == "ASP" else 1.325
        o2 = nerf_place(ca_pos, cb_pos, cg, o2_len, 120.0, ch2 + 180.0)
        atoms["CG"], atoms["OD1"], atoms[o2_nm] = cg, o1, o2

    elif aa3 in ("GLU", "GLN"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 0.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = nerf_place(ca_pos, cb_pos, cg, 1.515, 112.5, ch2)
        e1 = nerf_place(cb_pos, cg, cd, 1.250, 120.0, ch3)
        e2_nm = "OE2" if aa3 == "GLU" else "NE2"
        e2_len = 1.250 if aa3 == "GLU" else 1.325
        e2 = nerf_place(cb_pos, cg, cd, e2_len, 120.0, ch3 + 180.0)
        atoms["CG"], atoms["CD"], atoms["OE1"], atoms[e2_nm] = cg, cd, e1, e2

    elif aa3 == "LYS":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        ch4 = chi[3] if len(chi) > 3 else 180.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = nerf_place(ca_pos, cb_pos, cg, 1.525, 111.0, ch2)
        ce = nerf_place(cb_pos, cg, cd, 1.525, 111.0, ch3)
        nz = nerf_place(cg, cd, ce, 1.480, 111.0, ch4)
        atoms["CG"], atoms["CD"], atoms["CE"], atoms["NZ"] = cg, cd, ce, nz

    elif aa3 == "ARG":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        ch4 = chi[3] if len(chi) > 3 else 180.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = nerf_place(ca_pos, cb_pos, cg, 1.525, 111.0, ch2)
        ne = nerf_place(cb_pos, cg, cd, 1.460, 112.0, ch3)
        cz = nerf_place(cg, cd, ne, 1.330, 124.0, ch4)
        nh1 = nerf_place(cd, ne, cz, 1.330, 120.0, 0.0)
        nh2 = nerf_place(cd, ne, cz, 1.330, 120.0, 180.0)
        atoms["CG"], atoms["CD"], atoms["NE"], atoms["CZ"], atoms["NH1"], atoms["NH2"] = cg, cd, ne, cz, nh1, nh2

    elif aa3 in ("PHE", "TYR"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 85.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.500, 113.0, ch1)
        cd1 = nerf_place(ca_pos, cb_pos, cg, 1.390, 120.0, ch2)
        cd2 = nerf_place(ca_pos, cb_pos, cg, 1.390, 120.0, ch2 + 180.0)
        ce1 = nerf_place(cb_pos, cg, cd1, 1.390, 120.0, 180.0)
        ce2 = nerf_place(cb_pos, cg, cd2, 1.390, 120.0, 180.0)
        cz = nerf_place(cg, cd1, ce1, 1.390, 120.0, 0.0)
        atoms["CG"], atoms["CD1"], atoms["CD2"], atoms["CE1"], atoms["CE2"], atoms["CZ"] = cg, cd1, cd2, ce1, ce2, cz
        if aa3 == "TYR":
            atoms["OH"] = nerf_place(cd1, ce1, cz, 1.365, 120.0, 180.0)

    elif aa3 == "HIS":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 80.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.490, 113.0, ch1)
        nd1 = nerf_place(ca_pos, cb_pos, cg, 1.380, 126.0, ch2)
        cd2 = nerf_place(ca_pos, cb_pos, cg, 1.360, 126.0, ch2 + 180.0)
        ce1 = nerf_place(cb_pos, cg, nd1, 1.320, 108.0, 180.0)
        ne2 = nerf_place(cb_pos, cg, cd2, 1.370, 108.0, 180.0)
        atoms["CG"], atoms["ND1"], atoms["CD2"], atoms["CE1"], atoms["NE2"] = cg, nd1, cd2, ce1, ne2

    elif aa3 == "TRP":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 90.0
        cg = nerf_place(n_pos, ca_pos, cb_pos, 1.500, 113.0, ch1)
        cd1 = nerf_place(ca_pos, cb_pos, cg, 1.370, 127.0, ch2)
        cd2 = nerf_place(ca_pos, cb_pos, cg, 1.430, 126.0, ch2 + 180.0)
        ne1 = nerf_place(cb_pos, cg, cd1, 1.380, 109.0, 180.0)
        ce2 = nerf_place(cb_pos, cg, cd2, 1.400, 108.0, 180.0)
        ce3 = nerf_place(cb_pos, cg, cd2, 1.400, 133.0, 0.0)
        cz2 = nerf_place(cg, cd2, ce2, 1.400, 120.0, 180.0)
        cz3 = nerf_place(cg, cd2, ce3, 1.400, 120.0, 180.0)
        ch2 = nerf_place(cd2, ce2, cz2, 1.400, 120.0, 0.0)
        atoms["CG"], atoms["CD1"], atoms["CD2"], atoms["NE1"], atoms["CE2"] = cg, cd1, cd2, ne1, ce2
        atoms["CE3"], atoms["CZ2"], atoms["CZ3"], atoms["CH2"] = ce3, cz2, cz3, ch2

    return atoms


def pack_all_sidechains(
    seq: str,
    backbone_atoms: Sequence[Residue3D],
    existing_sg: Optional[Dict[int, Vec3]] = None,
) -> List[Dict[str, Vec3]]:
    n = len(seq)
    final_sc: List[Dict[str, Vec3]] = [{} for _ in range(n)]
    bb_pts: List[Tuple[int, Vec3]] = []
    for i, r in enumerate(backbone_atoms):
        for nm in ("N", "CA", "C", "O"):
            bb_pts.append((i, getattr(r, nm)))

    for i in range(n):
        code1 = seq[i]
        aa3 = AA_TABLE[code1].code3
        r = backbone_atoms[i]
        if code1 == "C" and existing_sg and i in existing_sg:
            final_sc[i] = {"CB": r.CB, "SG": existing_sg[i]}
            continue

        cand_rotamers = ROTAMER_LIBRARY.get(aa3, [()])
        best_sc = -1e9
        best_atoms: Dict[str, Vec3] = {}

        for chi in cand_rotamers:
            cand_atoms = build_sidechain_atoms(aa3, r.N, r.CA, r.C, r.CB, chi)
            if not cand_atoms:
                best_atoms = {}
                break

            clash_pen = 0.0
            min_dist = 5.0
            for anm, apos in cand_atoms.items():
                if anm == "CB":
                    continue
                rad_a = VDW_RADII.get(anm[0], 1.70)
                for res_idx, bpos in bb_pts:
                    if abs(res_idx - i) <= 1:
                        continue
                    d = _dist(apos, bpos)
                    min_dist = min(min_dist, d)
                    thr = 0.65 * (rad_a + 1.55)
                    if d < thr:
                        clash_pen += 12.0 * ((thr - d) ** 2)

                for j in range(max(0, i - 8), i):
                    for bnm, bpos in final_sc[j].items():
                        d = _dist(apos, bpos)
                        min_dist = min(min_dist, d)
                        thr = 0.65 * (rad_a + VDW_RADII.get(bnm[0], 1.70))
                        if d < thr:
                            clash_pen += 12.0 * ((thr - d) ** 2)

            score = min_dist - clash_pen
            if score > best_sc:
                best_sc = score
                best_atoms = cand_atoms

        final_sc[i] = best_atoms

    return final_sc""",
        """def _nerf_deg(a: Vec3, b: Vec3, c: Vec3, length: float, theta_deg: float, tau_deg: float) -> Vec3:
    return nerf_place(a, b, c, length, math.radians(theta_deg), math.radians(tau_deg))


def build_sidechain_atoms(
    aa3: str,
    n_pos: Vec3,
    ca_pos: Vec3,
    c_pos: Vec3,
    cb_pos: Optional[Vec3],
    chi: Tuple[float, ...],
) -> Dict[str, Vec3]:
    if aa3 == "GLY" or cb_pos is None:
        return {}
    if aa3 == "ALA":
        return {"CB": cb_pos}

    atoms: Dict[str, Vec3] = {"CB": cb_pos}

    if aa3 == "VAL":
        ch1 = chi[0] if chi else -60.0
        atoms["CG1"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1)
        atoms["CG2"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1 + 122.0)

    elif aa3 == "LEU":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.530, 110.0, ch1)
        atoms["CG"] = cg
        atoms["CD1"] = _nerf_deg(ca_pos, cb_pos, cg, 1.525, 110.5, ch2)
        atoms["CD2"] = _nerf_deg(ca_pos, cb_pos, cg, 1.525, 110.5, ch2 + 122.0)

    elif aa3 == "ILE":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 170.0
        cg1 = _nerf_deg(n_pos, ca_pos, cb_pos, 1.530, 110.5, ch1)
        cg2 = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 110.5, ch1 - 122.0)
        cd1 = _nerf_deg(ca_pos, cb_pos, cg1, 1.525, 111.0, ch2)
        atoms["CG1"], atoms["CG2"], atoms["CD1"] = cg1, cg2, cd1

    elif aa3 == "SER":
        ch1 = chi[0] if chi else -60.0
        atoms["OG"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.417, 110.5, ch1)

    elif aa3 == "THR":
        ch1 = chi[0] if chi else -60.0
        atoms["OG1"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.417, 109.5, ch1)
        atoms["CG2"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1 - 122.0)

    elif aa3 == "CYS":
        ch1 = chi[0] if chi else -60.0
        atoms["SG"] = _nerf_deg(n_pos, ca_pos, cb_pos, 1.810, 114.4, ch1)

    elif aa3 == "MET":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        sd = _nerf_deg(ca_pos, cb_pos, cg, 1.805, 112.5, ch2)
        ce = _nerf_deg(cb_pos, cg, sd, 1.790, 101.0, ch3)
        atoms["CG"], atoms["SD"], atoms["CE"] = cg, sd, ce

    elif aa3 == "PRO":
        ch1 = chi[0] if chi else 30.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.500, 104.0, ch1)
        cd = _nerf_deg(ca_pos, cb_pos, cg, 1.500, 104.0, -ch1)
        atoms["CG"], atoms["CD"] = cg, cd

    elif aa3 in ("ASP", "ASN"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 30.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.515, 112.5, ch1)
        o1 = _nerf_deg(ca_pos, cb_pos, cg, 1.250, 120.0, ch2)
        o2_nm = "OD2" if aa3 == "ASP" else "ND2"
        o2_len = 1.250 if aa3 == "ASP" else 1.325
        o2 = _nerf_deg(ca_pos, cb_pos, cg, o2_len, 120.0, ch2 + 180.0)
        atoms["CG"], atoms["OD1"], atoms[o2_nm] = cg, o1, o2

    elif aa3 in ("GLU", "GLN"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 0.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = _nerf_deg(ca_pos, cb_pos, cg, 1.515, 112.5, ch2)
        e1 = _nerf_deg(cb_pos, cg, cd, 1.250, 120.0, ch3)
        e2_nm = "OE2" if aa3 == "GLU" else "NE2"
        e2_len = 1.250 if aa3 == "GLU" else 1.325
        e2 = _nerf_deg(cb_pos, cg, cd, e2_len, 120.0, ch3 + 180.0)
        atoms["CG"], atoms["CD"], atoms["OE1"], atoms[e2_nm] = cg, cd, e1, e2

    elif aa3 == "LYS":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        ch4 = chi[3] if len(chi) > 3 else 180.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = _nerf_deg(ca_pos, cb_pos, cg, 1.525, 111.0, ch2)
        ce = _nerf_deg(cb_pos, cg, cd, 1.525, 111.0, ch3)
        nz = _nerf_deg(cg, cd, ce, 1.480, 111.0, ch4)
        atoms["CG"], atoms["CD"], atoms["CE"], atoms["NZ"] = cg, cd, ce, nz

    elif aa3 == "ARG":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 180.0
        ch3 = chi[2] if len(chi) > 2 else 180.0
        ch4 = chi[3] if len(chi) > 3 else 180.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.525, 111.0, ch1)
        cd = _nerf_deg(ca_pos, cb_pos, cg, 1.525, 111.0, ch2)
        ne = _nerf_deg(cb_pos, cg, cd, 1.460, 112.0, ch3)
        cz = _nerf_deg(cg, cd, ne, 1.330, 124.0, ch4)
        nh1 = _nerf_deg(cd, ne, cz, 1.330, 120.0, 0.0)
        nh2 = _nerf_deg(cd, ne, cz, 1.330, 120.0, 180.0)
        atoms["CG"], atoms["CD"], atoms["NE"], atoms["CZ"], atoms["NH1"], atoms["NH2"] = cg, cd, ne, cz, nh1, nh2

    elif aa3 in ("PHE", "TYR"):
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 85.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.500, 113.0, ch1)
        cd1 = _nerf_deg(ca_pos, cb_pos, cg, 1.390, 120.0, ch2)
        cd2 = _nerf_deg(ca_pos, cb_pos, cg, 1.390, 120.0, ch2 + 180.0)
        ce1 = _nerf_deg(cb_pos, cg, cd1, 1.390, 120.0, 180.0)
        ce2 = _nerf_deg(cb_pos, cg, cd2, 1.390, 120.0, 180.0)
        cz = _nerf_deg(cg, cd1, ce1, 1.390, 120.0, 0.0)
        atoms["CG"], atoms["CD1"], atoms["CD2"], atoms["CE1"], atoms["CE2"], atoms["CZ"] = cg, cd1, cd2, ce1, ce2, cz
        if aa3 == "TYR":
            atoms["OH"] = _nerf_deg(cd1, ce1, cz, 1.365, 120.0, 180.0)

    elif aa3 == "HIS":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 80.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.490, 113.0, ch1)
        nd1 = _nerf_deg(ca_pos, cb_pos, cg, 1.380, 126.0, ch2)
        cd2 = _nerf_deg(ca_pos, cb_pos, cg, 1.360, 126.0, ch2 + 180.0)
        ce1 = _nerf_deg(cb_pos, cg, nd1, 1.320, 108.0, 180.0)
        ne2 = _nerf_deg(cb_pos, cg, cd2, 1.370, 108.0, 180.0)
        atoms["CG"], atoms["ND1"], atoms["CD2"], atoms["CE1"], atoms["NE2"] = cg, nd1, cd2, ce1, ne2

    elif aa3 == "TRP":
        ch1 = chi[0] if len(chi) > 0 else -60.0
        ch2 = chi[1] if len(chi) > 1 else 90.0
        cg = _nerf_deg(n_pos, ca_pos, cb_pos, 1.500, 113.0, ch1)
        cd1 = _nerf_deg(ca_pos, cb_pos, cg, 1.370, 127.0, ch2)
        cd2 = _nerf_deg(ca_pos, cb_pos, cg, 1.430, 126.0, ch2 + 180.0)
        ne1 = _nerf_deg(cb_pos, cg, cd1, 1.380, 109.0, 180.0)
        ce2 = _nerf_deg(cb_pos, cg, cd2, 1.400, 108.0, 180.0)
        ce3 = _nerf_deg(cb_pos, cg, cd2, 1.400, 133.0, 0.0)
        cz2 = _nerf_deg(cg, cd2, ce2, 1.400, 120.0, 180.0)
        cz3 = _nerf_deg(cg, cd2, ce3, 1.400, 120.0, 180.0)
        atom_ch2 = _nerf_deg(cd2, ce2, cz2, 1.400, 120.0, 0.0)
        atoms["CG"], atoms["CD1"], atoms["CD2"], atoms["NE1"], atoms["CE2"] = cg, cd1, cd2, ne1, ce2
        atoms["CE3"], atoms["CZ2"], atoms["CZ3"], atoms["CH2"] = ce3, cz2, cz3, atom_ch2

    return atoms


def pack_all_sidechains(
    seq: str,
    backbone_atoms: Sequence[ResidueCoords],
    existing_sg: Optional[Dict[int, Vec3]] = None,
) -> List[Dict[str, Vec3]]:
    n = len(seq)
    final_sc: List[Dict[str, Vec3]] = [{} for _ in range(n)]
    bb_pts: List[Tuple[int, Vec3]] = [
        (i, getattr(r, nm))
        for i, r in enumerate(backbone_atoms)
        for nm in ("N", "CA", "C", "O")
    ]

    for i in range(n):
        code1 = seq[i]
        aa3 = AA_TABLE[code1].code3
        r = backbone_atoms[i]
        if code1 == "C" and existing_sg and i in existing_sg and r.CB is not None:
            final_sc[i] = {"CB": r.CB, "SG": existing_sg[i]}
            continue

        cand_rotamers = ROTAMER_LIBRARY.get(aa3, [()])
        best_sc = -1e9
        best_atoms: Dict[str, Vec3] = {}
        nearby_j = [j for j in range(i) if _dist2(r.CA, backbone_atoms[j].CA) < 196.0]

        for chi in cand_rotamers:
            cand_atoms = build_sidechain_atoms(aa3, r.N, r.CA, r.C, r.CB, chi)
            if not cand_atoms:
                best_atoms = {}
                break

            clash_pen = 0.0
            min_dist = 5.0
            for anm, apos in cand_atoms.items():
                if anm == "CB":
                    continue
                rad_a = VDW_RADII.get(anm[0], 1.70)
                for res_idx, bpos in bb_pts:
                    if abs(res_idx - i) <= 1:
                        continue
                    d = _dist(apos, bpos)
                    min_dist = min(min_dist, d)
                    thr = 0.65 * (rad_a + 1.55)
                    if d < thr:
                        clash_pen += 12.0 * ((thr - d) ** 2)

                for j in nearby_j:
                    for bnm, bpos in final_sc[j].items():
                        d = _dist(apos, bpos)
                        min_dist = min(min_dist, d)
                        thr = 0.65 * (rad_a + VDW_RADII.get(bnm[0], 1.70))
                        if d < thr:
                            clash_pen += 12.0 * ((thr - d) ** 2)

            score = min_dist - clash_pen
            if score > best_sc:
                best_sc = score
                best_atoms = cand_atoms

        final_sc[i] = best_atoms

    return final_sc""",
        "sidechain builder and packing",
    )

    # 4. Rebalance H-bond vs short-range (j - i <= 4) hydro & update analytic H-bond gradient
    src = replace_once(
        src,
        """                            if align_co > 0.42 and align_nh > 0.42:
                                hb_val = -2.05 * math.sqrt(align_co * align_nh) * math.exp(-((d_on - 2.90) ** 2) / 0.32)
                                hb_edges.append((o_idx, n_idx, hb_val))

            if j >= i + 3:
                d_sc = max(1e-6, _dist(pi_sc, pj_sc))
                hj = rj.aa.core_hydro
                if d_sc < 12.0:
                    if hi > 0.0 and hj > 0.0:
                        strength = math.sqrt(hi * hj)
                        hy = -0.55 * strength * math.exp(-((d_sc - 5.7) ** 2) / 5.2)""",
        """                            if align_co > 0.42 and align_nh > 0.42:
                                hb_val = -2.55 * math.sqrt(align_co * align_nh) * math.exp(-((d_on - 2.90) ** 2) / 0.32)
                                hb_edges.append((o_idx, n_idx, hb_val))

            if j >= i + 3:
                d_sc = max(1e-6, _dist(pi_sc, pj_sc))
                hj = rj.aa.core_hydro
                if d_sc < 12.0:
                    if hi > 0.0 and hj > 0.0:
                        strength = math.sqrt(hi * hj)
                        hy_scale = 0.45 if (j - i) <= 4 else 1.0
                        hy = -0.55 * hy_scale * strength * math.exp(-((d_sc - 5.7) ** 2) / 5.2)""",
        "hbond & local hydro balance",
    )

    src = replace_once(
        src,
        "            w_hb = -2.05 * math.exp(-((L_b - 2.90) ** 2) / 0.32)\n",
        "            w_hb = -2.55 * math.exp(-((L_b - 2.90) ** 2) / 0.32)\n",
        "hbond gradient prefactor",
    )

    # 5. Add HELIX_HB restraint & remove duplicate RG_COMPACT branch in compute_energy_and_grad
    src = replace_once(
        src,
        """            elif ob.kind in ("RG_COMPACT", "RG_EXPAND"):
                pass
            elif ob.kind == "RG_COMPACT":
                pass""",
        """            elif ob.kind == "HELIX_HB":
                if rj.aa.code1 != "P":
                    d_on = max(1e-6, _dist(ri.O, rj.N))
                    if d_on > ob.target_dist:
                        h_val, h_der = (
                            _huber(d_on - ob.target_dist, 4.0)
                            if use_huber_restraints
                            else (0.5 * (d_on - ob.target_dist) ** 2, d_on - ob.target_dist)
                        )
                        restraint_pen += restraint_scale * ob.weight * 2.2 * h_val
                        if need_grad:
                            add_pair_grad(gO, ob.i, gN, ob.j, ri.O, rj.N, restraint_scale * ob.weight * 2.2 * h_der / d_on)
                d_ca = max(1e-6, _dist(ri.CA, rj.CA))
                if d_ca > 6.35 or d_ca < 5.85:
                    t_ca = 6.35 if d_ca > 6.35 else 5.85
                    diff = d_ca - t_ca
                    restraint_pen += restraint_scale * ob.weight * 0.9 * diff * diff
                    if need_grad:
                        add_pair_grad(gCA, ob.i, gCA, ob.j, ri.CA, rj.CA, restraint_scale * ob.weight * 1.8 * diff / d_ca)
            elif ob.kind in ("RG_COMPACT", "RG_EXPAND"):
                pass""",
        "HELIX_HB energy & grad",
    )

    # 6. Lossless dual-arm IMASM encoding for BETA_STRAND and CYS_LOOP
    src = replace_once(
        src,
        """        elif mk == "E":
            modules.append("∈⊤⋈≺⊥⋈∋")
        elif mk == "PPII":
            modules.append("∈⊤⋈⊙⊥⋈∋")
        elif mk == "CYS_LOOP":
            modules.append("∈⊤⋈⊥≺∋")""",
        """        elif mk == "E":
            modules.append("∈⊤⋈≺⊥⋈≺∋")
        elif mk == "PPII":
            modules.append("∈⊤⋈⊙⊥⋈∋")
        elif mk == "CYS_LOOP":
            modules.append("∈⊤≺⋈⊥≺⋈∋")""",
        "lossless protein IMASM modules",
    )

    # 7. Emit HELIX_HB obligations in deduce_folding_plan
    src = replace_once(
        src,
        """    m_strands = max(2, len(deduced_motifs))
    init_gens: List[BraidGenerator] = []""",
        """    for s, e, mk in deduced_motifs:
        if mk == "H" and (e - s) >= 5:
            for hi in range(s, e - 4):
                hj = hi + 4
                if (hi, hj) not in seen_pairs:
                    obligations.append(DeducedContactObligation(hi, hj, "HELIX_HB", 2.95, 2.2, ONLY_T))
                    seen_pairs.add((hi, hj))

    m_strands = max(2, len(deduced_motifs))
    init_gens: List[BraidGenerator] = []""",
        "HELIX_HB obligations in plan",
    )

    # 8. Match H-bond threshold and fix modulo-3 turn sawtooth in analyze_realized_geometry
    src = replace_once(
        src,
        """                    if align_co > 0.42 and align_nh > 0.42:
                        hb_val = -2.05 * math.sqrt(align_co * align_nh) * math.exp(-((d_on - 2.90) ** 2) / 0.32)
                        if hb_val <= -0.60:
                            hb_raw.append((o_idx, n_idx, hb_val))""",
        """                    if align_co > 0.42 and align_nh > 0.42:
                        hb_val = -2.55 * math.sqrt(align_co * align_nh) * math.exp(-((d_on - 2.90) ** 2) / 0.32)
                        if hb_val <= -0.74:
                            hb_raw.append((o_idx, n_idx, hb_val))""",
        "realized geometry hbond threshold",
    )

    src = replace_once(
        src,
        """    # 3. Turns (T)
    for i in range(max(0, n - 3)):
        if ss[i] == "C" and (turn3[i] or (i < n - 4 and turn4[i]) or _dist(residues[i].CA, residues[i + 3].CA) < 7.0):
            for k in range(i + 1, min(n, i + 3)):
                if ss[k] == "C":
                    ss[k] = "T\"""",
        """    # 3. Turns (T)
    ss_snap = list(ss)
    for i in range(max(0, n - 3)):
        if ss_snap[i] not in ("H", "G", "E") and (
            turn3[i] or (i < n - 4 and turn4[i]) or _dist(residues[i].CA, residues[i + 3].CA) < 6.8
        ):
            for k in range(i + 1, min(n, i + 3)):
                if ss[k] == "C":
                    ss[k] = "T\"""",
        "turn assignment snapshot",
    )

    # 9. Emit all packed heavy sidechain atoms in canonical PDB_ATOM_ORDER
    src = replace_once(
        src,
        """    serial = 1
    sg_serials: Dict[int, int] = {}
    for r in residues:
        res_name, res_seq = r.aa.code3, r.index + 1
        bfac = max(5.0, min(60.0, 22.0 - 2.0 * r.aa.kd_hydro + (8.0 if ss[r.index] == "T" else 0.0)))
        atoms: List[Tuple[str, Vec3, str]] = [(" N  ", r.N, " N"), (" CA ", r.CA, " C"), (" C  ", r.C, " C"), (" O  ", r.O, " O")]
        if r.CB is not None:
            atoms.append((" CB ", r.CB, " C"))
        if r.SG is not None:
            atoms.append((" SG ", r.SG, " S"))
        for atom_name, pos, elem in atoms:
            if atom_name == " SG ":
                sg_serials[r.index] = serial
            lines.append(
                f"ATOM  {serial:5d} {atom_name:4s} {res_name:3s} A{res_seq:4d}    "
                f"{pos[0]:8.3f}{pos[1]:8.3f}{pos[2]:8.3f}{1.00:6.2f}{bfac:6.2f}          {elem:>2s}  "
            )
            serial += 1""",
        """    serial = 1
    sg_serials: Dict[int, int] = {}
    for r in residues:
        res_name, res_seq = r.aa.code3, r.index + 1
        bfac = max(5.0, min(60.0, 22.0 - 2.0 * r.aa.kd_hydro + (8.0 if ss[r.index] == "T" else 0.0)))
        bb_map: Dict[str, Optional[Vec3]] = {
            "N": r.N, "CA": r.CA, "C": r.C, "O": r.O, "CB": r.CB, "SG": r.SG,
        }
        order = PDB_ATOM_ORDER.get(res_name, ["N", "CA", "C", "O", "CB"])
        for nm in order:
            pos = r.sidechain_atoms.get(nm)
            if pos is None:
                pos = bb_map.get(nm)
            if pos is None:
                continue
            if nm == "SG":
                sg_serials[r.index] = serial
            atom_name = f" {nm:<3s}"
            elem = f" {nm[0]}"
            lines.append(
                f"ATOM  {serial:5d} {atom_name:4s} {res_name:3s} A{res_seq:4d}    "
                f"{pos[0]:8.3f}{pos[1]:8.3f}{pos[2]:8.3f}{1.00:6.2f}{bfac:6.2f}          {elem:>2s}  "
            )
            serial += 1""",
        "all-atom PDB emission",
    )

    # 10. Protect H/E interiors in Stage 3A/3B, stabilize helices in Stage 5, fix RG_EXPAND bound,
    #     and pack sidechains before formatting the PDB
    src = replace_once(
        src,
        """    freeze_foldon_interiors = [True] * n
    for s, e, m in plan.deduced_motifs:
        if m in ("T", "PPII", "CYS_LOOP"):
            for k in range(s, e):
                freeze_foldon_interiors[k] = False
        else:
            freeze_foldon_interiors[s] = False
            freeze_foldon_interiors[e - 1] = False
    for ci, cj in plan.cys_brackets:
        for k in (ci - 1, ci, ci + 1, cj - 1, cj, cj + 1):
            if 0 <= k < n:
                freeze_foldon_interiors[k] = False
    freeze_foldon_interiors[0] = False
    freeze_foldon_interiors[n - 1] = False""",
        """    helix_or_strand_interior = [False] * n
    for s, e, m in plan.deduced_motifs:
        if m in ("H", "E") and (e - s) >= 4:
            for k in range(s + 1, e - 1):
                helix_or_strand_interior[k] = True

    freeze_foldon_interiors = [True] * n
    for s, e, m in plan.deduced_motifs:
        if m in ("T", "PPII", "CYS_LOOP"):
            for k in range(s, e):
                freeze_foldon_interiors[k] = False
        else:
            freeze_foldon_interiors[s] = False
            freeze_foldon_interiors[e - 1] = False
    for ci, cj in plan.cys_brackets:
        for k in (ci - 1, ci, ci + 1, cj - 1, cj, cj + 1):
            if 0 <= k < n and not helix_or_strand_interior[k]:
                freeze_foldon_interiors[k] = False
    freeze_foldon_interiors[0] = False
    freeze_foldon_interiors[n - 1] = False""",
        "Stage 3A foldon interior protection",
    )

    src = replace_once(
        src,
        """    res_chk_ss = build_backbone_3d(seq, phis, psis)
    if any(
        _dist(
            res_chk_ss[ci].CB if res_chk_ss[ci].CB is not None else res_chk_ss[ci].CA,
            res_chk_ss[cj].CB if res_chk_ss[cj].CB is not None else res_chk_ss[cj].CA,
        ) > 4.6
        for ci, cj in plan.cys_brackets
    ):
        phis, psis, e_s3 = _lbfgs_minimize(
            seq, phis, psis, plan.contact_obligations,
            restraint_scale=0.60, clash_weight=0.70, covalent_ss_scale=4.5,
            max_iters=45, max_step_deg=12.0, freeze_mask=None,
            use_huber_restraints=True,
        )""",
        """    def _ss_unsealed(p_arr: Sequence[float], s_arr: Sequence[float]) -> bool:
        r_chk = build_backbone_3d(seq, p_arr, s_arr)
        return any(
            _dist(
                r_chk[ci].CB if r_chk[ci].CB is not None else r_chk[ci].CA,
                r_chk[cj].CB if r_chk[cj].CB is not None else r_chk[cj].CA,
            ) > 4.6
            for ci, cj in plan.cys_brackets
        )

    if _ss_unsealed(phis, psis):
        phis, psis, e_s3 = _lbfgs_minimize(
            seq, phis, psis, plan.contact_obligations,
            restraint_scale=0.75, clash_weight=0.70, covalent_ss_scale=4.5,
            max_iters=45, max_step_deg=12.0, freeze_mask=freeze_foldon_interiors,
            use_huber_restraints=True,
        )
        if _ss_unsealed(phis, psis):
            phis, psis, e_s3 = _lbfgs_minimize(
                seq, phis, psis, plan.contact_obligations,
                restraint_scale=0.65, clash_weight=0.70, covalent_ss_scale=4.5,
                max_iters=45, max_step_deg=12.0, freeze_mask=None,
                use_huber_restraints=True,
            )""",
        "Stage 3B guarded disulfide closure",
    )

    src = replace_once(
        src,
        """    has_hairpin_hb = any(ob.kind == "HAIRPIN_HB" for ob in plan.contact_obligations)
    has_sheet_hb = any(ob.kind == "SHEET_HB" for ob in plan.contact_obligations)
    has_pure_beta_sheet = has_sheet_hb and (not plan.cys_brackets) and (
        not any(mk == "H" and (e - s) >= 8 for s, e, mk in plan.deduced_motifs)
    )
    phase_b_scale = 0.38 if (has_hairpin_hb or has_pure_beta_sheet) else (0.20 if has_sheet_hb else 0.0)""",
        """    has_hairpin_hb = any(ob.kind == "HAIRPIN_HB" for ob in plan.contact_obligations)
    has_sheet_hb = any(ob.kind == "SHEET_HB" for ob in plan.contact_obligations)
    has_helix_hb = any(ob.kind == "HELIX_HB" for ob in plan.contact_obligations)
    has_pure_beta_sheet = has_sheet_hb and (not plan.cys_brackets) and (
        not any(mk == "H" and (e - s) >= 8 for s, e, mk in plan.deduced_motifs)
    )
    phase_b_scale = 0.38 if (has_hairpin_hb or has_pure_beta_sheet) else (0.24 if (has_sheet_hb or has_helix_hb) else 0.0)""",
        "Stage 5 phase_b_scale for helices",
    )

    src = replace_once(
        src,
        "        if cand_e.clash_count <= best_e.clash_count and cand_e.rg > best_e.rg and cand_e.rg <= 2.28 * (len(seq) ** 0.38):\n",
        "        if cand_e.clash_count <= best_e.clash_count and cand_e.rg > best_e.rg and cand_e.rg <= 2.28 * (len(seq) ** 0.38) + 1.15:\n",
        "RG_EXPAND acceptance guard",
    )

    src = replace_once(
        src,
        """        elif ob.kind in ("HAIRPIN_HB", "SHEET_HB"):
            sat = _dist(ri.CA, rj.CA) <= ob.target_dist + 1.0""",
        """        elif ob.kind in ("HAIRPIN_HB", "SHEET_HB"):
            sat = _dist(ri.CA, rj.CA) <= ob.target_dist + 1.0
        elif ob.kind == "HELIX_HB":
            sat = _dist(ri.O, rj.N) <= ob.target_dist + 0.75""",
        "HELIX_HB satisfaction check",
    )

    src = replace_once(
        src,
        """    # Stage 7: Fixed-Point Re-entry Terminal Closure (μ ∘ δ = id & ⊣)
    assert Sixteen3.mu(*pl_state.delta()) == pl_state
    pdb_text = _format_pdb(
        seq, ss_realized, sheet_pairs, best_res, disulfides, best_e,
        knot_profile, realized_tuple, addr, r_bk, plan.protein_imasm, pl_state
    )
    reentry_trace.append(ReentryStageTrace(
        "7_FIXED_POINT_REENTRY", "Re-entry Fixed Point μ∘δ=id", "⋈ ⊙ ⊣",
        realized_tuple, pl_state, plan.protein_imasm.sixteen3_readout, best_e.total, best_e.clash_count,
        f"Protein sealed in closed knot/fold equivalence class ⊣ (SS={''.join(ss_realized)})."
    ))
    # Stage 7: All-Atom Sidechain Rotamer Placement & Packaging
    sg_dict = {b.res_i: best_res[b.res_i].SG for b in disulfides if best_res[b.res_i].SG is not None}
    sg_dict.update({b.res_j: best_res[b.res_j].SG for b in disulfides if best_res[b.res_j].SG is not None})
    all_sc = pack_all_sidechains(seq, best_res, sg_dict)
    for idx_sc, sc_atoms in enumerate(all_sc):
        best_res[idx_sc].sidechain_atoms = sc_atoms""",
        """    # Stage 7: All-Atom Sidechain Rotamer Placement & Packaging
    sg_dict = {b.res_i: best_res[b.res_i].SG for b in disulfides if best_res[b.res_i].SG is not None}
    sg_dict.update({b.res_j: best_res[b.res_j].SG for b in disulfides if best_res[b.res_j].SG is not None})
    all_sc = pack_all_sidechains(seq, best_res, sg_dict)
    for idx_sc, sc_atoms in enumerate(all_sc):
        best_res[idx_sc].sidechain_atoms = sc_atoms

    # Stage 8: Fixed-Point Re-entry Terminal Closure (μ ∘ δ = id & ⊣)
    assert Sixteen3.mu(*pl_state.delta()) == pl_state
    pdb_text = _format_pdb(
        seq, ss_realized, sheet_pairs, best_res, disulfides, best_e,
        knot_profile, realized_tuple, addr, r_bk, plan.protein_imasm, pl_state
    )
    reentry_trace.append(ReentryStageTrace(
        "8_FIXED_POINT_REENTRY", "Re-entry Fixed Point μ∘δ=id", "⋈ ⊙ ⊣",
        realized_tuple, pl_state, plan.protein_imasm.sixteen3_readout, best_e.total, best_e.clash_count,
        f"Protein sealed in closed knot/fold equivalence class ⊣ (SS={''.join(ss_realized)})."
    ))""",
        "pack sidechains before PDB",
    )

    # 11. Extend self-test and clean up --benchmark in argparse
    src = replace_once(
        src,
        """    lys = fold_sequence(lys_seq, max_ratchet_cycles=3)
    assert len(lys.disulfides) == 4, f"Expected 4 Lysozyme disulfides, got {lys.disulfides} (strained={lys.strained_cys_pairs})"
    assert lys.energy.clash_count == 0, f"Lysozyme clashes remaining: {lys.energy.clash_count}"

    print(""",
        """    assert typing.get_type_hints(pack_all_sidechains)["backbone_atoms"] is not None
    thr_sc = build_sidechain_atoms("THR", (0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0), place_l_cb((0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0)), (-60.0,))
    ile_sc = build_sidechain_atoms("ILE", (0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0), place_l_cb((0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0)), (-60.0, 170.0))
    trp_sc = build_sidechain_atoms("TRP", (0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0), place_l_cb((0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0)), (-60.0, 90.0))
    cb_ref = place_l_cb((0.0, 0.0, 0.0), (1.458, 0.0, 0.0), (2.009, 1.422, 0.0))
    assert _dot(_cross(_sub(thr_sc["OG1"], cb_ref), _sub((1.458, 0.0, 0.0), cb_ref)), _sub(thr_sc["CG2"], cb_ref)) < 0.0, "THR must be (2S,3R)"
    assert _dot(_cross(_sub((1.458, 0.0, 0.0), cb_ref), _sub(ile_sc["CG1"], cb_ref)), _sub(ile_sc["CG2"], cb_ref)) > 0.0, "ILE must be (2S,3S)"
    assert 1.30 < _dist(trp_sc["CZ3"], trp_sc["CH2"]) < 1.45, "TRP indole ring closure failed"
    assert all(chig.imasm_protein.pair_recovers_input) and chig.imasm_protein.sixteen3_readout == "A"
    assert " CG2 THR" in chig.pdb_text or " CD2 TYR" in chig.pdb_text

    crambin = fold_sequence("TTCCPSIVARSNFNVCRLPGTPEALCATYTGCIIIPGATCPGDYAN", max_ratchet_cycles=3)
    assert crambin.energy.clash_count == 0 and len(crambin.disulfides) == 3
    assert "H" in "".join(crambin.ss_assignment) and "HELIX " in crambin.pdb_text, f"Crambin helix lost: {''.join(crambin.ss_assignment)}"

    lys = fold_sequence(lys_seq, max_ratchet_cycles=3)
    assert len(lys.disulfides) == 4, f"Expected 4 Lysozyme disulfides, got {lys.disulfides} (strained={lys.strained_cys_pairs})"
    assert lys.energy.clash_count == 0, f"Lysozyme clashes remaining: {lys.energy.clash_count}"

    print(""",
        "self-test invariants",
    )

    src = replace_once(
        src,
        """def main(argv: Optional[Sequence[str]] = None) -> int:
    if '--benchmark' in (sys.argv[1:] if argv is None else argv):
        return run_nmr_benchmark()
    parser = argparse.ArgumentParser(description="Grammar + Prima Logica + Braid-Knot Deterministic Protein Folder -> PDB")
    parser.add_argument("sequence", nargs="?", help="1-letter AA sequence or path to FASTA/text file")
    parser.add_argument("-o", "--output", default="folded_protein.pdb", help="Output .pdb path")
    parser.add_argument("--cycles", type=int, default=3, help="Max ratchet cycles")
    parser.add_argument("--verbose-residues", action="store_true", help="Print per-residue characterization table")
    parser.add_argument("--json-report", default=None, help="Optional JSON telemetry path")
    parser.add_argument("--self-test", action="store_true", help="Run mathematical & folding self-test suite")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()
    if not args.sequence:
        parser.error("sequence is required unless --self-test is passed")""",
        """def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Grammar + Prima Logica + Braid-Knot Deterministic Protein Folder -> PDB")
    parser.add_argument("sequence", nargs="?", help="1-letter AA sequence or path to FASTA/text file")
    parser.add_argument("-o", "--output", default="folded_protein.pdb", help="Output .pdb path")
    parser.add_argument("--cycles", type=int, default=3, help="Max ratchet cycles")
    parser.add_argument("--verbose-residues", action="store_true", help="Print per-residue characterization table")
    parser.add_argument("--json-report", default=None, help="Optional JSON telemetry path")
    parser.add_argument("--self-test", action="store_true", help="Run mathematical & folding self-test suite")
    parser.add_argument("--benchmark", action="store_true", help="Run 17-protein NMR benchmark suite")
    args = parser.parse_args(argv)

    if args.benchmark:
        return run_nmr_benchmark()
    if args.self_test:
        return run_self_test()
    if not args.sequence:
        parser.error("sequence is required unless --self-test or --benchmark is passed")""",
        "argparse --benchmark option",
    )

    return src


def main() -> int:
    parser = argparse.ArgumentParser(description="Apply fixes to deterministic_folder.py")
    parser.add_argument("target", nargs="?", default="deterministic_folder.py", help="Path to deterministic_folder.py")
    parser.add_argument("--dry-run", action="store_true", help="Validate anchors without modifying target")
    args = parser.parse_args()

    target = Path(args.target)
    original = target.read_text(encoding="utf-8")
    patched = apply_all_patches(original)

    if args.dry_run:
        print(f"Dry run OK: all patch anchors verified against {target}")
        return 0

    backup = target.with_suffix(target.suffix + ".bak")
    backup.write_text(original, encoding="utf-8")
    target.write_text(patched, encoding="utf-8")
    print(f"Patched {target} (backup saved to {backup})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())