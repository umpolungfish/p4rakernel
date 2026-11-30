#!/usr/bin/env python3
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

ROOT = Path.cwd()
env = os.environ.copy()
STAGE1_BIN = ROOT.parent / "build" / "stage1" / "bin"
if STAGE1_BIN.is_dir():
    env["PATH"] = f"{STAGE1_BIN}:{env.get('PATH', '')}"


def run_lake(args: list[str], timeout_s: int = 240) -> tuple[int, str]:
    res = subprocess.run(
        ["lake", *args],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    return res.returncode, (res.stdout + "\n" + res.stderr).strip()


def must_replace(text: str, old: str, new: str, label: str) -> str:
    if old not in text:
        raise RuntimeError(f"Missing anchor for {label}")
    return text.replace(old, new)


LOCAL_TAMAGAWA_OLD = '''def W11a1_localTamagawa (p : ℕ) [Fact p.Prime] : LocalTamagawaData W11a1 p where
  componentGroup := if p = 11 then ZMod 5 else PUnit
  componentGroup_addCommGroup := by
    split_ifs <;> infer_instance
  componentGroup_finite := by
    split_ifs <;> infer_instance
  goodReduction_trivial hGood := by
    by_cases hp11 : p = 11
    · subst hp11
      exact absurd hGood (by convert W11a1_not_goodReductionAt_11)
    · simp only [hp11, ↓reduceIte]
      exact Nat.card_unique

theorem W11a1_tamagawa_11_eq_five :
    tamagawaValue W11a1_localTamagawa 11 = 5 := by
  unfold tamagawaValue
  rw [dif_pos (by norm_num : Nat.Prime 11)]
  dsimp only [W11a1_localTamagawa]
  rw [if_pos rfl, Nat.card_zmod]'''

LOCAL_TAMAGAWA_NEW = '''def W11a1_localTamagawa (p : ℕ) [Fact p.Prime] : LocalTamagawaData W11a1 p where
  componentGroup := PUnit
  componentGroup_addCommGroup := inferInstance
  componentGroup_finite := inferInstance
  goodReduction_trivial _ := Nat.card_unique

theorem W11a1_tamagawa_11_eq_one :
    tamagawaValue W11a1_localTamagawa 11 = 1 := by
  unfold tamagawaValue
  rw [dif_pos (by norm_num : Nat.Prime 11)]
  dsimp only [W11a1_localTamagawa]
  exact Nat.card_unique'''

OPT_VOL_PATCH = '''
/-- Exact rank-0 BSD arithmetic volume on `W11a1_optimal` (`11a1`: `y^2 + y = x^3 - x^2 - 10x - 20`,
Kodaira `I_5`, `c₁₁ = 5`, `|E_tors| = 5`, `|Sha| = 1`): `V_{11a1} = Ω · 1 · 1 · 5 / 5² = Ω / 5`. -/
theorem W11a1_optimal_arithmeticVolume_eq_period_div_five
    (d : BSDArithmeticFactors 0)
    (hBad : d.badPrimes = {11})
    (hSha : d.shaOrder = 1)
    (hTam11 : d.tamagawaNumber 11 = 5)
    (hTor : d.torsionOrder = 5) :
    d.arithmeticVolume = d.realPeriod / 5 := by
  have hreg : d.regulator = 1 := by
    unfold BSDArithmeticFactors.regulator
    rw [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  have htam : d.tamagawaProduct = 5 := by
    unfold BSDArithmeticFactors.tamagawaProduct
    rw [hBad, Finset.prod_singleton, hTam11]
    norm_num
  unfold BSDArithmeticFactors.arithmeticVolume
  rw [hreg, hSha, htam, hTor]
  norm_num
  ring
'''


def main() -> int:
    files = {
        "analytic": ROOT / "Imscribing/Millennium/TrilatticeBSD11a1Analytic.lean",
        "global": ROOT / "Imscribing/Millennium/TrilatticeBSD11a1Global.lean",
        "core": ROOT / "Imscribing/Millennium/TrilatticeBSDCoreProofs.lean",
        "mod": ROOT / "Imscribing/Millennium/BSD_W11a1_Modularity.lean",
        "descent": ROOT / "Imscribing/Millennium/BSD_W11a1_Descent.lean",
    }
    backups = {k: p.read_text(encoding="utf-8") for k, p in files.items()}

    try:
        an = backups["analytic"]
        for old, new, lbl in [
            ("volume `Ω / 5`", "volume `Ω / 25` (`11a3`, `c₁₁ = 1`)", "an doc"),
            ("W11a1_arithmeticVolume_eq_period_div_five", "W11a1_arithmeticVolume_eq_period_div_25", "an name"),
            ("(hTam11 : d.tamagawaNumber 11 = 5)", "(hTam11 : d.tamagawaNumber 11 = 1)", "an hTam11"),
            ("d.arithmeticVolume = d.realPeriod / 5 :=", "d.arithmeticVolume = d.realPeriod / 25 :=", "an eq"),
            ("have htam : d.tamagawaProduct = 5 :=", "have htam : d.tamagawaProduct = 1 :=", "an htam"),
            ("  rw [hreg, hSha, htam, hTor]\n  norm_num\n  ring", "  rw [hreg, hSha, htam, hTor]\n  norm_num", "an norm_num"),
            ("(hPeriod : periodData.realPeriod = 5 * (m.L11 1).re)", "(hPeriod : periodData.realPeriod = 25 * (m.L11 1).re)", "an hPeriod"),
            ("(hTam11 : tamagawaValue tamagawaData 11 = 5)", "(hTam11 : tamagawaValue tamagawaData 11 = 1)", "an hTam11 val"),
            ("inv.toBSDArithmeticFactors.arithmeticVolume = periodData.realPeriod / 5", "inv.toBSDArithmeticFactors.arithmeticVolume = periodData.realPeriod / 25", "an hVol"),
            ("Complex.ofReal (5 * (m.L11 1).re / 5)", "Complex.ofReal (25 * (m.L11 1).re / 25)", "an ofReal"),
        ]:
            an = must_replace(an, old, new, lbl)
        files["analytic"].write_text(an, encoding="utf-8")

        gl = backups["global"]
        for old, new, lbl in [
            ("(hPeriod : periodData.realPeriod = 5 * (m.L11 1).re)", "(hPeriod : periodData.realPeriod = 25 * (m.L11 1).re)", "gl hPeriod"),
            ("(hTam11 : tamagawaValue tamagawaData 11 = 5)", "(hTam11 : tamagawaValue tamagawaData 11 = 1)", "gl hTam11"),
        ]:
            gl = must_replace(gl, old, new, lbl)
        files["global"].write_text(gl, encoding="utf-8")

        co = backups["core"]
        for old, new, lbl in [
            (LOCAL_TAMAGAWA_OLD, LOCAL_TAMAGAWA_NEW, "core localTamagawa"),
            ("5 * (K11_L11 1).re", "25 * (K11_L11 1).re", "core hPeriod"),
            ("W11a1_tamagawa_11_eq_five", "W11a1_tamagawa_11_eq_one", "core tam11"),
        ]:
            co = must_replace(co, old, new, lbl)
        files["core"].write_text(co, encoding="utf-8")

        mo = backups["mod"]
        mo = must_replace(mo, "5 * (K11_L11 1).re", "25 * (K11_L11 1).re", "mod hPeriod")
        files["mod"].write_text(mo, encoding="utf-8")

        de = backups["descent"]
        if "theorem W11a1_optimal_arithmeticVolume_eq_period_div_five" not in de:
            anchor = "end Imscribing.Millennium.TrilatticeBSD"
            idx = de.rfind(anchor)
            assert idx != -1
            files["descent"].write_text(de[:idx] + OPT_VOL_PATCH + "\n" + anchor + "\n", encoding="utf-8")

        TARGETS = [
            "Imscribing.Millennium.BSD",
            "Imscribing.Millennium.BSD_Resolution",
            "Imscribing.Millennium.BSD_Witness",
            "Imscribing.Millennium.BSD_Complete_Witness",
            "Imscribing.Millennium.BSD_MathBridge",
            "Imscribing.Millennium.BSD_GateInhabitants",
            "Imscribing.Millennium.BSD_ABC_ThetaBridge",
            "Imscribing.Millennium.Clay_WitnessedClosure",
            "Imscribing.Millennium.TrilatticeBSD",
            "Imscribing.Millennium.TrilatticeBSDArithmetic",
            "Imscribing.Millennium.TrilatticeBSDCoreProofs",
            "Imscribing.Millennium.TrilatticeBSD11a1Fourier",
            "Imscribing.Millennium.TrilatticeBSD11a1Analytic",
            "Imscribing.Millennium.TrilatticeBSD11a1Global",
            "Imscribing.Millennium.TrilatticeBSDResolution",
            "Imscribing.Millennium.TrilatticeBSDUnconditional",
            "Imscribing.Millennium.TrilatticeBSDLeadingTerm",
            "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry",
            "Imscribing.Millennium.BSD_W11a1_Descent",
            "Imscribing.Millennium.BSD_W11a1_Modularity",
            "Imscribing.Millennium.BSD_Global_Bridge",
            "Imscribing.MillenniumParaconsistent.ParaconsistentBSD",
            "Imscribing.Primitives.BSD_2adic",
        ]
        rc_all, out_all = run_lake(["build", *TARGETS], 300)
        print(f"=== All 23 BSD Targets Build: exit={rc_all} ===")
        if rc_all != 0:
            for k, p in files.items():
                p.write_text(backups[k], encoding="utf-8")
            print(out_all)
            print("Rolled back all modified files.")
            return rc_all

    except Exception:
        for k, p in files.items():
            p.write_text(backups[k], encoding="utf-8")
        raise

    sa = ROOT / "Imscribing/Scratch/ProverScratch.lean"
    existed = sa.exists()
    orig_sa = sa.read_text(encoding="utf-8") if existed else None
    try:
        sa.write_text(
            "import Imscribing.Millennium.BSD_W11a1_Descent\n"
            "import Imscribing.Millennium.BSD_W11a1_Modularity\n"
            "import Imscribing.Millennium.BSD_Global_Bridge\n\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_tamagawa_11_eq_one\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_arithmeticVolume_eq_period_div_25\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_from_kernel\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_on_globalMinimal\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_no_dirichlet\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_of_eichler_and_descent\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_optimal_arithmeticVolume_eq_period_div_five\n",
            encoding="utf-8",
        )
        rc_ax, out_ax = run_lake(["build", "Imscribing.Scratch.ProverScratch"], 120)
        print(f"=== Kernel #print axioms: exit={rc_ax} ===")
        for line in out_ax.splitlines():
            if "Imscription.lean:" not in line and any(
                k in line for k in ("info:", "error:", "Classical", "Quot", "Lean", "sorry", "axiom")
            ):
                print(line)
    finally:
        if existed and orig_sa is not None:
            sa.write_text(orig_sa, encoding="utf-8")
        elif not existed:
            sa.unlink(missing_ok=True)

    defs_path = ROOT / ".lake/packages/mathlib/Mathlib/NumberTheory/NumberField/Discriminant/Defs.lean"
    if defs_path.exists():
        print("\n=== Mathlib NumberField/Discriminant/Defs.lean ===")
        for i, line in enumerate(defs_path.read_text(encoding="utf-8").splitlines(), start=1):
            print(f"{i:4d}: {line}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())