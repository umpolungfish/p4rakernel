# FINAL SINGULAR BSD KERNEL AUDIT (`lake build` only)

## OVERALL VERDICT: `FAIL — GAPS DETECTED`

| Gate | Status | Detail |
|---|---|---|
| BSD_Resolution + 290bdd45 lake build | `FAIL` | `main_build=0, LeadingTerm=1, ArithGeom=1, wired_in_BSD_Resolution=False` |
| lake build Imscribing.AuditBSD execution | `FAIL` | `audit_build=124` |
| Zero sorry/admit/csimp/implemented_by in Imscribing/ | `FAIL` | `sorry=388, overrides=1` |
| Zero native_decide in Imscribing/Millennium/ | `FAIL` | `hits=949` |
| Zero Custom Axioms / Opaques / Unsafe in Imscribing.* | `FAIL` | `axioms=-1, opaques=-1, unsafe/partial=-1` |
| Zero Non-Std Axiom Deps in Focus Modules & Targets | `FAIL` | `nonstd_hits=-1` |
| Non-Vacuity: arithmeticRank != analyticOrderAtOne by rfl & no True stubs | `FAIL` | `` |

## Git & Kernel Metadata
- HEAD: `290bdd45` | Status: `## p4rakernel...origin/p4rakernel
 M Imscribing/Millennium/StarkClassNumberLink.lean
?? scripts/final_bsd_audit.py`
- Lean: `/home/mrnob0dy666/imsgct/p4rakernel/build/stage1/bin/lean` (`Lean (version 4.28.0, x86_64-linux-gnu, commit 8748af9a80ad37a2b8a559931094635de429ace2, Release)`)
- `b3ab66c9..HEAD` commits:
```
290bdd45 Merge bsd-leading-term-layer into p4rakernel
59a37123 Derive Tamagawa positivity from component group identity
8fa2d13e Derive Tate-Shafarevich cardinality from localization kernel
f87a5c34 Fix finite Sha instance transport
b1e46a48 Tie BSD volume to Sha, Tamagawa and Tate duality
b9bfa06e Add trilattice BSD leading-term interface
```
- `b3ab66c9..HEAD` diff:
```
.../TrilatticeBSDArithmeticGeometry.lean           | 413 +++++++++++++++++++++
 .../Millennium/TrilatticeBSDLeadingTerm.lean       | 174 +++++++++
 2 files changed, 587 insertions(+)
```
- `lake build` main exit=0
```
ℹ [341/371] Replayed Imscribing.Primitives.Imscription
info: Imscribing/Primitives/Imscription.lean:476:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"
info: Imscribing/Primitives/Imscription.lean:670:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"
Build completed successfully (8058 jobs).

warning: plausible: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/plausible' has local changes
warning: LeanSearchClient: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/LeanSearchClient' has local changes
warning: importGraph: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/importGraph' has local changes
warning: proofwidgets: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/proofwidgets' has local changes
warning: aesop: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/aesop' has local changes
warning: Qq: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Qq' has local changes
warning: batteries: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/batteries' has local changes
warning: Cli: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Cli' has local changes
```
- `lake build TrilatticeBSDLeadingTerm` exit=1
```
warning: plausible: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/plausible' has local changes
warning: LeanSearchClient: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/LeanSearchClient' has local changes
warning: importGraph: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/importGraph' has local changes
warning: proofwidgets: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/proofwidgets' has local changes
warning: aesop: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/aesop' has local changes
warning: Qq: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Qq' has local changes
warning: batteries: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/batteries' has local changes
warning: Cli: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Cli' has local changes
error: unknown target `Imscribing.Millennium.TrilatticeBSDLeadingTerm`
```
- `lake build TrilatticeBSDArithmeticGeometry` exit=1
```
warning: plausible: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/plausible' has local changes
warning: LeanSearchClient: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/LeanSearchClient' has local changes
warning: importGraph: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/importGraph' has local changes
warning: proofwidgets: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/proofwidgets' has local changes
warning: aesop: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/aesop' has local changes
warning: Qq: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Qq' has local changes
warning: batteries: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/batteries' has local changes
warning: Cli: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Cli' has local changes
error: unknown target `Imscribing.Millennium.TrilatticeBSDArithmeticGeometry`
```

## Source Hazards in `Imscribing/`
- `compiler_override` (1):
```lean
Imscribing/Paraconsistent/MultiplicativeReentry.lean:22: @[csimp] theorem multiply_native : multiply = multiplyFast :=
```
- `unsafe` (1):
```lean
Imscribing/Paraconsistent/Paraconsistent.lean:38: unsafe def enableParaconsistent : IO Unit :=
```
- `partial` (150):
```lean
Imscribing/Barriers.lean:41: |          | (partial) Missing  |   complexity theory barely formalized in Lean           |
Imscribing/CL9NK_Chain.lean:32: wedge-dimensional (finite), moat-cross topology, partial parity.
Imscribing/CLINK.lean:419: "Φ: 𐑿 → 𐑬  (parity: quantum→partial Z2)",
Imscribing/CLINK.lean:422: ["Φ: 𐑬 → 𐑹  (parity: partial Z2→Frobenius-special)",
Imscribing/CLINK.lean:431: ["Φ: 𐑿 → 𐑬  (parity: quantum→partial Z2)",
Imscribing/CLINK.lean:447: ["Φ: 𐑸 → 𐑹  (parity: partial Z2→Frobenius-special)"]
Imscribing/Classical/ErdosProblem16.lean:54: Numerically the partial sums do not settle either: −0.00329 at N = 10 000 is the
Imscribing/Classical/ErdosTuranReduction.lean:36: lemmas remain partial consequences, not a reduction equivalent to the full
Imscribing/Decomposition.lean:73: | .loll  => some 2    -- τ ∼ T: partial resolution
Imscribing/EudoxusSixKeys.lean:36: -- Reason: structured multi-stage process with partial symmetry (P=𐑬),
Imscribing/FrancisBacon.lean:42: -- P=𐑬: partial symmetry between Sulphur and Mercury
Imscribing/FullyNestedFactorMachine.lean:14: partial def arev (n x : UInt64) : UInt64 :=
Imscribing/FullyNestedFactorMachine.lean:25: partial def phase (n a fuel : UInt64) : UInt64 :=
Imscribing/LeanOnlyMembraneMain.lean:11: partial def primeWellReturn (source : Nat) (term : Term) : IO Unit := do
Imscribing/LeanOnlyMembraneMain.lean:30: partial def runUntil {N : Nat} (deadline : Nat) (m : Membrane N) :
Imscribing/LeanOnlyMembraneMain.lean:123: partial def selectUntil {initial : Term} (deadline : Nat)
Imscribing/LeanOnlyMembraneMain.lean:173: throw (IO.userError "partial Prime Well source product changed")
Imscribing/Millennium/BSD.lean:80: BSD has the richest landscape of partial results of any Millennium Problem:
Imscribing/Millennium/BSD.lean:285: Known partial results that do NOT discharge the sorry:
Imscribing/Millennium/BSD.lean:349: -- §9. Known partial results (all MathlibGaps here)
Imscribing/Millennium/BSD.lean:426: BSD has a large proved partial result: analytic rank ≤ 1 fully handled. -/
Imscribing/Millennium/BSD_GateInhabitants.lean:15: (3) BSDTateShaGate inhabited: Ш(E/ℚ) finiteness conjecture — partial results exist.
Imscribing/Millennium/BSD_GateInhabitants.lean:71: boundary between the proven partial cases and the open general case. -/
Imscribing/Millennium/BSD_GateInhabitants.lean:73: sha_obstruction : True  -- Ш(E/ℚ) finite conjecture; partial results exist
Imscribing/Millennium/BSD_GateInhabitants.lean:120: is open. The gate is inhabited as a witness to the conjecture's partial status:
Imscribing/Millennium/BoundaryLog.lean:233: -- the block split of partial sums
Imscribing/Millennium/BoundaryLog.lean:292: -- partial sums of the raw series converge to ∑' Rp
Imscribing/Millennium/Collatz.lean:325: combined with number-theoretic constraints). This is a PROVED partial result.
Imscribing/Millennium/Collatz.lean:532: Z₂-protected partial result.
Imscribing/Millennium/Collatz.lean:595: and Γ (thigh vs ice). This is the structurally closest partial result.
Imscribing/Millennium/Collatz.lean:603: Two different O₂ partial results — same tier, different path.
Imscribing/Millennium/Collatz.lean:805: pattern of partial results for hard problems: change the statement
Imscribing/Millennium/Cramer.lean:155: gap. The conjecture does not exploit this symmetry fully — hence partial,
Imscribing/Millennium/Cramer.lean:629: | Φ | 𐑬 (partial Z₂) | 𐑹 (Frobenius-special) |
Imscribing/Millennium/Dixmier.lean:80: [6]  𐑧 — Slow kinetics. Open since 1968; partial results accumulate slowly.
Imscribing/Millennium/EilenbergGanea.lean:17: (2) Known partial results
Imscribing/Millennium/Erdos/Collatz_Proof_Skeleton.lean:25: -- conjecture is an open mathematical problem. The partial proof handles:
Imscribing/Millennium/Erdos/DifferenceSets_Complete.lean:15: --   <=𐑬 (partial parity - sufficiency/necessity split)
Imscribing/Millennium/Erdos/PolynomAsymptotics.lean:53: infinitely often contributes only finitely much to any given partial
Imscribing/Millennium/Erdos/PolynomAsymptotics.lean:144: finitely much extra to any particular partial sum — which is exactly why
Imscribing/Millennium/Erdos/PolynomAsymptotics.lean:148: /-- The trivial partial-sum bound, from `M_k ≥ 1`. -/
Imscribing/Millennium/Erdos/Problems/Problem0143.lean:35: /-- The partial harmonic sum over A ∩ [1,n] -/
Imscribing/Millennium/Erdos/Proofs/MontgomeryVaughan220/Fundamental.lean:505: variables are the successive partial sums in a fivefold convolution; this
Imscribing/Millennium/Erdos/SubgroupOrders.lean:48: Tier: O₂dag (partial resolution: some aspects classified, lattice open).
Imscribing/Millennium/ErdosFormalize.lean:118: Erdős–Fuchs is about the error term in the partial sums of the representation
Imscribing/Millennium/FieldTheoreticMacrocycle.lean:37: partial parity, quantum fidelity, moderate kinetics, local cardinality,
Imscribing/Millennium/FieldTheoreticMacrocycle.lean:93: partial parity, thermal fidelity, moderate kinetics, maximal cardinality,
Imscribing/Millennium/GeneralizedPipeline.lean:217: "partial differential", "elliptic", "parabolic", "hyperbolic",
Imscribing/Millennium/Goldbach.lean:15: -- §6  Chen's Theorem — the partial bridge
Imscribing/Millennium/Goldbach.lean:72: This is the best known partial result toward binary Goldbach. -/
Imscribing/Millennium/Goldbach.lean:230: Chen's Theorem (1966) achieves a partial result by loosening one prime to
Imscribing/Millennium/Goldbach.lean:324: Both sit at O₁ — critical but unprotected. Both have partial results
Imscribing/Millennium/GoldbachABC.lean:12: (3) Known partial results with proofs or references
Imscribing/Millennium/GrothendieckA.lean:23: (4) Known partial results
Imscribing/Millennium/GrothendieckA.lean:28: Φ: 𐑬→𐑯  — partial symmetry → full symmetry (complete decomposition)
Imscribing/Millennium/GrothendieckA.lean:270: - Φ (partial→full symmetry): weight 1.0
Imscribing/Millennium/GrothendieckA.lean:322: **Current (Φ=𐑬, partial symmetry)**:
Imscribing/Millennium/GrothendieckA.lean:349: -- "decomposition exists but is partial" to "decomposition
Imscribing/Millennium/GrothendieckA.lean:488: - Φ (symmetry): partial → complete primitive decomposition
Imscribing/Millennium/Hodge.lean:68: · Abelian varieties (Lefschetz, Mumford): partial results, not general.
Imscribing/Millennium/Hodge.lean:297: Contrast with RH: ZeroFreeStrip 0 has no known instances; partial results give only
Imscribing/Millennium/Hodge.lean:298: ZeroFreeStrip δ(t) for shrinking δ. Here, partial results DO give instances —
Imscribing/Millennium/Hodge_Descent.lean:547: Known partial results:
Imscribing/Millennium/Hodge_Descent.lean:802: --          complex-plane (partial self-modeling — we know the Hodge
Imscribing/Millennium/Hodge_ThresholdCrossing.lean:70: UPWARD in the partial order of each primitive.
Imscribing/Millennium/LSeriesConv.lean:7: boundedness — partial sums of a `ZMod N`-periodic sequence with total sum zero
Imscribing/Millennium/LSeriesConv.lean:8: are bounded by the total variation `∑ ‖ψ j‖`; (3) Dirichlet test — bounded partial
Imscribing/Millennium/LSeriesConv.lean:10: `ψ : ZMod N → ℂ` with `∑ ψ = 0`, the partial sums of `ψ(n)/(n+1)` converge.
Imscribing/Millennium/LSeriesConv.lean:46: /-- Abel tail estimate: if the partial sums of `z` are bounded by `B` and `d` is
Imscribing/Millennium/LSeriesConv.lean:144: /-- Boundedness of partial sums of a residue-class sequence with zero total sum. -/
Imscribing/Millennium/LSeriesConv.lean:176: /-- Dirichlet test: bounded partial sums against an antitone null sequence of
Imscribing/Millennium/LSeriesConv.lean:213: the partial sums of `ψ(n) / (n+1)` converge. -/
Imscribing/Millennium/LValOne.lean:8: equals the limit of the classical partial sums `∑_{1 ≤ n ≤ K} Ψ(n)/n`
Imscribing/Millennium/LValOne.lean:11: Route: for real `s ≥ 1` the partial sums `∑_{n<K} (n+1)^{-s}•Ψ(n+1)` converge
Imscribing/Millennium/LValOne.lean:66: /-- The `s`-partial sums in `LSeries` alignment. -/
Imscribing/Millennium/LValOne.lean:70: /-- The boundedness input: partial sums of `zseq` are bounded by the total
Imscribing/Millennium/LonelyRunner.lean:378: has full symmetry (nun) vs. Twin Prime's partial ℤ₂ (out), and
Imscribing/Millennium/LonelyRunner.lean:434: | P         | nun         | out         | symmetry: full → partial ℤ₂ |
Imscribing/Millennium/LonelyRunner.lean:447: scaling, time-reversal) while the Twin Prime has only partial ℤ₂ (swap
Imscribing/Millennium/OPN.lean:245: · N is not divisible by 105 = 3·5·7 (various partial results)
```
- `axiom_or_opaque` (474):
```lean
Imscribing/AgentSelf.lean:67: axiom emerald_tensor_axiom_C_valid :
Imscribing/AgentSelf.lean:71: axiom emerald_tensor_axiom_B_valid :
Imscribing/AutopoieticConvergence_UPDATED.lean:52: axiom hammingDistance_self (p : Program) : hammingDistance p p = 0
Imscribing/AutopoieticConvergence_UPDATED.lean:56: axiom transitionMap (w : ℝ) (p : Program) : Program
Imscribing/BealDualProof.lean:87: axiom exponent_gt_two_implies_hyperbolic (x y z : Nat) (hx : x > 2) (hy : y > 2) (hz : z > 2) :
Imscribing/BealDualProof.lean:392: axiom modularity_theorem : ∀ (_E : Nat → Nat → Nat → Prop), True → True
Imscribing/BealDualProof.lean:397: axiom ribet_level_lowering : ∀ (a b c p : Nat),
Imscribing/BealDualProof.lean:479: axiom beal_prime_mixed_exponents (p q r : Nat)
Imscribing/BealProof/BealDualProof.lean:87: axiom exponent_gt_two_implies_hyperbolic (x y z : Nat) (hx : x > 2) (hy : y > 2) (hz : z > 2) :
Imscribing/BealProof/BealDualProof.lean:392: axiom modularity_theorem : ∀ (_E : Nat → Nat → Nat → Prop), True → True
Imscribing/BealProof/BealDualProof.lean:397: axiom ribet_level_lowering : ∀ (a b c p : Nat),
Imscribing/BealProof/BealDualProof.lean:479: axiom beal_prime_mixed_exponents (p q r : Nat)
Imscribing/BealProof/BealProof/BealDualProof.lean:87: axiom exponent_gt_two_implies_hyperbolic (x y z : Nat) (hx : x > 2) (hy : y > 2) (hz : z > 2) :
Imscribing/BealProof/BealProof/BealDualProof.lean:392: axiom modularity_theorem : ∀ (_E : Nat → Nat → Nat → Prop), True → True
Imscribing/BealProof/BealProof/BealDualProof.lean:397: axiom ribet_level_lowering : ∀ (a b c p : Nat),
Imscribing/BealProof/BealProof/BealDualProof.lean:479: axiom beal_prime_mixed_exponents (p q r : Nat)
Imscribing/Classical/APIntersectingFamily.lean:200: axiom exceptionalFamily_isAP_large_axiom (N : ℕ) (hN : N ≥ 5) (_ : ¬ N ≤ 10) :
Imscribing/Classical/APIntersectingFamily.lean:204: axiom exceptionalFamily_card_large_axiom (N : ℕ) (hN : N ≥ 5) (_ : ¬ N ≤ 10) :
Imscribing/Classical/APIntersectingFamily.lean:281: axiom upper_bound_small_N (N : ℕ) (hN : N ≤ 10) (F : Finset (Finset ℕ))
Imscribing/Classical/APIntersectingFamily.lean:295: axiom upper_bound_large_N (N : ℕ) (hN : N > 10) (F : Finset (Finset ℕ))
Imscribing/Classical/DifferenceSetSyndetic.lean:43: axiom difference_set_syndetic :
Imscribing/Classical/ErdosLaxDivergence.lean:28: axiom erdos_lax_axiom :
Imscribing/Classical/ErdosPropertyP.lean:60: axiom exists_set_sqrt_density_property_P :
Imscribing/Classical/ErdosPropertyP.lean:68: axiom density_upper_bound_property_P :
Imscribing/Classical/ErdosPropertyP.lean:76: axiom summable_reciprocal_property_P :
Imscribing/Classical/HajnalSpecker.lean:38: axiom exists_hajnal_specker_graph :
Imscribing/Classical/InfiniteSidon.lean:189: axiom union_isSidon (C : ℕ) (η : ℝ) (hCpos : C > 0) :
Imscribing/Classical/InfiniteSidon.lean:225: axiom counting_asymptotic (η : ℝ) (hη : η > 0) :
Imscribing/Classical/MatchingSDR.lean:43: axiom matching_sdr_growth :
Imscribing/Classical/RamseyAsymptotics.lean:18: opaque ramsey_number (k : ℕ) {V : Type*} (G : SimpleGraph V) : ℕ
Imscribing/Classical/RamseyAsymptotics.lean:21: opaque K3 : SimpleGraph (Fin 3)
Imscribing/Classical/RamseyAsymptotics.lean:24: opaque odd_cycle (n : ℕ) : SimpleGraph (Fin (2 * n + 1))
Imscribing/Classical/RamseyAsymptotics.lean:30: axiom ramsey_K3_lower_bound :
Imscribing/Classical/RamseyAsymptotics.lean:37: axiom ramsey_odd_cycle_upper_bound (n : ℕ) (hn : n ≥ 2) :
Imscribing/Classical/Solitary10.lean:238: axiom descent_36631_noncaprime (u : ℕ) (hu : u > 0)
Imscribing/Classical/Solitary10.lean:241: axiom descent_331_pow3_noncaprime (r : ℕ) (hr : r > 0)
Imscribing/Classical/Solitary10.lean:244: axiom descent_31_pow3_noncaprime (r : ℕ) (hr : r > 0)
Imscribing/Classical/Solitary10.lean:247: axiom descent_5_pow3_noncaprime (q : ℕ) (hq : q > 0)
Imscribing/Classical/Szemeredi.lean:81: opaque AP_count (k : ℕ) (f : ℕ → ℝ) : ℝ
Imscribing/Classical/Szemeredi.lean:84: opaque gowers_norm (s N : ℕ) (f : ℕ → ℝ) : ℝ
Imscribing/Classical/Szemeredi.lean:87: opaque Nilsequence : ℕ → Type
Imscribing/Classical/Szemeredi.lean:90: opaque nilseq_eval {s : ℕ} : Nilsequence s → ℕ → ℂ
Imscribing/Classical/Szemeredi.lean:93: opaque nilseq_complexity {s : ℕ} (ψ : Nilsequence s) : ℕ
Imscribing/Classical/Szemeredi.lean:103: axiom counting_lemma (k N : ℕ) (hk : k ≥ 3) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
Imscribing/Classical/Szemeredi.lean:110: axiom gowers_norm_lower_bound (k N : ℕ) (hk : k ≥ 3) (A : Finset ℕ)
Imscribing/Classical/Szemeredi.lean:117: axiom inverse_theorem (k N : ℕ) (hk : k ≥ 3) (f : ℕ → ℝ)
Imscribing/Classical/Szemeredi.lean:124: axiom arithmetic_regularity (s N : ℕ) (ψ : Nilsequence s) (ε : ℝ) (hε : ε > 0) :
Imscribing/Classical/Szemeredi.lean:136: axiom density_increment (k N : ℕ) (hk : k ≥ 3) (A : Finset ℕ)
Imscribing/Classical/Szemeredi.lean:149: axiom szemeredi_axiom (k : ℕ) (hk : k ≥ 3) :
Imscribing/Classical/Szemeredi.lean:172: axiom bloom_sisask_upper_bound :
Imscribing/Classical/Szemeredi.lean:186: axiom kelley_meka_upper_bound :
Imscribing/Classical/TriangleTiling.lean:37: axiom lazzari_cavallaro_partition (n : ℕ) (hn : n ≥ 1) :
Imscribing/Classical/UnitDistanceDiameterOne.lean:26: axiom hopf_pannwitz_bound :
Imscribing/Classical/UnitDistancePhaseTransition.lean:35: axiom unit_distance_planar :
Imscribing/Classical/UnitDistancePhaseTransition.lean:40: axiom unit_distance_spatial :
Imscribing/Classical/UnitDistancePhaseTransition.lean:47: axiom unit_distance_phase_transition :
Imscribing/DerivedNonCommutativeMotivicCohomology.lean:256: axiom ax_closure_property_verification : (μ ∘ δ) = id
Imscribing/Erdos3.lean:44: axiom harmonic_divergence_iff_lim_ax :
Imscribing/Erdos3.lean:55: axiom erdos_szekeres_ax :
Imscribing/Erdos3.lean:66: axiom szemeredi_ax :
Imscribing/Erdos3.lean:81: axiom primes_harmonic_diverges_ax :
Imscribing/Erdos3.lean:88: axiom green_tao_ax :
Imscribing/Erdos3.lean:95: axiom prime_number_theorem_ax :
Imscribing/Erdos3.lean:108: axiom sum_reciprocal_primes_asymptotic_ax :
Imscribing/Erdos3.lean:123: axiom exists_divergent_zero_density_ax :
Imscribing/IGFunctor.lean:226: axiom igProtoCopy_isDagger (s : Imscription) (h : imscriptionTier s = .O_inf) :
Imscribing/IGMorphism.lean:169: axiom paralogical_dagger {a b : Imscription}
Imscribing/IGMorphism.lean:175: axiom paralogical_dagger_depth {a b : Imscription}
Imscribing/IGMorphism.lean:254: axiom paralogicalLift {a b : Imscription} :
Imscribing/IGMorphism.lean:259: axiom paralogicalLift_depth {a b : Imscription} (p : IGProtocol a b) :
Imscribing/ManuscriptSpine/Questions.lean:55: axiom f_smooth_not_uniform :
Imscribing/ManuscriptSpine/Questions.lean:63: axiom sylvester_rational_sum_characterization
Imscribing/ManuscriptSpine/Questions.lean:105: axiom totient_infinite_preimages_false (p : ℕ) (hp : Nat.Prime p) (hp_odd : p > 2) :
Imscribing/ManuscriptSpine/Questions.lean:124: axiom min_omega_grows :
Imscribing/ManuscriptSpine/Questions.lean:132: axiom phi_divides_n_plus_a (a : ℤ) :
Imscribing/ManuscriptSpine/Questions.lean:146: axiom threshold_not_eventually_monotone (n : ℕ) (hn : n > 1) :
Imscribing/ManuscriptSpine/Questions.lean:207: axiom bose_chowla_bound (h n : ℕ) (hpos : h > 0) (hn : n > 0) :
Imscribing/ManuscriptSpine/Questions.lean:216: axiom ramsey_R3k_lower_bound : ∃ (c : ℝ), c > 0 ∧
Imscribing/ManuscriptSpine/Questions.lean:234: axiom W_2_3_value : vanderWaerden 2 3 = 9
Imscribing/ManuscriptSpine/Questions.lean:248: axiom S_3_value : schur_number 3 = 14
```
- `sorry_or_admit` (388):
```lean
Imscribing/BCReentryNativeAdapter.lean:7: This file IS compiled; the sorry is eliminated.
Imscribing/Barriers.lean:17: The sorry in a Lean proof can fail to be dischargeable for three distinct reasons:
Imscribing/Barriers.lean:19: **MathlibGap**: The theorem IS proved in the literature. The sorry exists because
Imscribing/Barriers.lean:23: **OpenProblem**: No proof of the theorem exists in mathematics. The sorry cannot
Imscribing/Barriers.lean:26: **MissingFoundation**: The sorry requires constructing a mathematical *object* whose
Imscribing/Barriers.lean:58: /-- Classification of why a Lean sorry cannot be discharged. -/
Imscribing/Barriers.lean:63: /-- No proof of the theorem exists. This sorry cannot be discharged because
Imscribing/Barriers.lean:66: /-- The sorry requires inhabiting a type that does not exist as a rigorous
Imscribing/Barriers.lean:89: -- §3. The sorry boundary for each problem (typed axioms)
Imscribing/Barriers.lean:92: -- Each sorry is named as the exact proposition that cannot be inhabited. These
Imscribing/Barriers.lean:136: Two-layer sorry: `euler_opn_structure` (MathlibGap — proved by Euler 1747, not in Mathlib)
Imscribing/Barriers.lean:171: for a MissingFoundation problem, the sorry *cannot be stated* as a proposition
Imscribing/Barriers.lean:179: -- §5. The sorry depth ordering
Imscribing/Barriers.lean:183: Stacked sorries occur when sorry B depends on sorry A being discharged first. -/
Imscribing/Barriers.lean:185: | .RH    => 1  -- ZeroFreeStrip 0 (one sorry, everything else proved)
Imscribing/Barriers.lean:186: | .Hodge => 1  -- algebraic cycle representative (one sorry)
Imscribing/Barriers.lean:187: | .PvsNP => 1  -- circuit lower bound (one sorry; complexity infrastructure is separate)
Imscribing/Barriers.lean:188: | .NS    => 1  -- global regularity certificate (one sorry)
Imscribing/Barriers.lean:189: | .YM    => 2  -- existence (sorry 1) THEN mass gap (sorry 2, depends on sorry 1)
Imscribing/Barriers.lean:190: | .BSD   => 2  -- 3-adic input (sorry 1, MathlibGap) + BSD formula (sorry 2, OpenProblem)
Imscribing/Barriers.lean:191: | .OPN   => 2  -- Euler decomposition (sorry 1, MathlibGap) + nonexistence (sorry 2)
Imscribing/Barriers.lean:193: /-- YM and BSD share sorry depth 2, but for different reasons:
Imscribing/Barriers.lean:194: · YM: sorry 2 is *not statable* without sorry 1 (stacked dependency)
Imscribing/Barriers.lean:195: · BSD: sorry 2 is statable independently (parallel, not stacked) -/
Imscribing/Barriers.lean:208: Each Millennium Problem's sorry boundary corresponds to a missing primitive certificate
Imscribing/Biochem/NativePairFoldOperator.lean:183: which containing support families admit the addressed shell channel. -/
Imscribing/CancellationNecessity.lean:7: ExtensionRegister. NOT compiled. No `sorry`. See LIKELY FRICTION at the bottom.
Imscribing/CatalogImmutability.lean:13: BelnapSplitFuse.lean builds ✓ 22 theorems *sans* sorry
Imscribing/Classical/APIntersectingFamily.lean:197: -- ─── Large-N structural inputs (honest axioms, zero sorry) ───────────────────
Imscribing/Classical/APIntersectingFamily.lean:318: for N≤10, sorry for N>10), upper bound = C(N,2)+3 (conjecture).
Imscribing/Classical/BoseChowla.lean:19: That is the whole proof, and it is formalized below — no `sorry`,
Imscribing/Classical/ErdosStrausDecomposition.lean:163: it was a `sorry` here. A `sorry` asserts what it stands under, so this one
Imscribing/Classical/HeckeLandau.lean:4: -- Uses Mathlib directly. Every sorry is an honest open problem marker.
Imscribing/Classical/Solitary10.lean:233: -- ─── Deep  p-adic residual axioms (honest open markers, zero sorry) ───────────
Imscribing/Classical/Solitary10.lean:236: -- zero `sorry` and the boundary is named.
Imscribing/Classical/Solitary10.lean:256: --       ¬Coprime: deeper (7|u or 5233|u); sorry (level 3+)
Imscribing/Classical/Solitary10.lean:257: --     ¬Coprime: 331|t → σ(331³·r)=50946765·r; sorry (deeper 331-adic)
Imscribing/Conjectures/ErdosStrausDecomposition.lean:13: where 4/n is 4/3. Five `sorry`s stood where the proofs would have caught it,
Imscribing/Conjectures/ErdosStrausDecomposition.lean:24: n ≡ 1 (mod 4):            open, and isolated as a single `sorry` there
Imscribing/Erdos710_smooth_growth.lean:18: argument. No `sorry`, admitted asymptotics, custom axioms,
Imscribing/ExtensionRegister.lean:11: NOT compiled. No `sorry`. See LIKELY FRICTION at the bottom.
Imscribing/GodelCompletenessAudit.lean:22: -- CONTROL (run once, recorded here so the library carries no live `sorry`):
Imscribing/GodelCompletenessAudit.lean:23: --   theorem control_holed : ∃ n, n = n + 1 := by sorry
Imscribing/GodelOntological.lean:4: theorem closed sans sorry.
Imscribing/ManuscriptSpine/Questions.lean:9: are stated as explicit `axiom`s (honest open/deep markers, zero `sorry`).
Imscribing/ManuscriptSpine/Questions.lean:104: Kept as an explicit axiom so nothing is claimed by sorry; do not use. -/
Imscribing/ManuscriptSpine/Questions.lean:523: Zero `sorry` in this module: every formalized claim is either proved or
Imscribing/Mechane.lean:14: Layer 6: Proof Scaffold Generator (zero-sorry Lean terms)
Imscribing/Millennium/BSD.lean:3: -- Every sorry is an honest marker. Two layers are MathlibGap; one is OpenProblem.
Imscribing/Millennium/BSD.lean:210: /- **Mordell-Weil Theorem** (Layer 1a sorry — MathlibGap).
Imscribing/Millennium/BSD.lean:225: This sorry WILL go away as Mathlib's arithmetic geometry grows. -/
Imscribing/Millennium/BSD.lean:247: /- **Mazur's Torsion Theorem** (Layer 1b sorry — MathlibGap).
Imscribing/Millennium/BSD.lean:261: This sorry WILL eventually go away (it requires modular curve theory in Mathlib,
Imscribing/Millennium/BSD.lean:272: /- **BSD Rank Conjecture** (Layer 2 sorry — OpenProblem).
Imscribing/Millennium/BSD.lean:276: This sorry IS NOT a Mathlib gap. The objects are well-defined
Imscribing/Millennium/BSD.lean:278: The sorry is the conjecture itself.
Imscribing/Millennium/BSD.lean:281: The sorry is logically PARALLEL to `mordell_weil` and `mazur_torsion`:
Imscribing/Millennium/BSD.lean:282: · BSD can be stated (and this sorry written) without discharging Layer 1a/1b.
Imscribing/Millennium/BSD.lean:285: Known partial results that do NOT discharge the sorry:
Imscribing/Millennium/BSD.lean:300: -- §7. Parallel sorry structure — Layer analysis
Imscribing/Millennium/BSD.lean:322: -- §8. The sorry boundary — what must be inhabited
Imscribing/Millennium/BSD_Complete_Witness.lean:369: All theorems in this module are *sans* sorry.
Imscribing/Millennium/BanachMeasure.lean:552: "*sans* sorry:  yes (no `sorry` markers)\n" ++
Imscribing/Millennium/BiochemicalMassGapUnification.lean:21: --  precise Lean statements and marks, with `sorry`, every cross-identification
Imscribing/Millennium/BiochemicalMassGapUnification.lean:24: --  CHECKED (no sorry — cited from existing files, OR independently confirmed
Imscribing/Millennium/BiochemicalMassGapUnification.lean:48: --    • `fork_is_AAY` / `fuse_is_CAR` are cited as imported theorems (valid zero-sorry
Imscribing/Millennium/BiochemicalMassGapUnification.lean:102: -- §1a. CHECKED grammar / arithmetic facts (verbatim citations, zero sorry)
Imscribing/Millennium/Collatz.lean:496: to comparing finite constructor values. Zero `sorry` markers. The mathematical
Imscribing/Millennium/ContinuumMacrocycle.lean:319: -- §8. IMMUTABLE THEOREMS (decide-closed, *sans* sorry)
Imscribing/Millennium/CrystalBoot.lean:11: -- A `sorry` anywhere in this file and the init system refuses to boot.
Imscribing/Millennium/CrystalBoot.lean:209: -- Compilation IS the boot. Remove any `sorry` and systemd refuses to start.
Imscribing/Millennium/Dixmier.lean:48: with honest sorry markers.
Imscribing/Millennium/Dixmier.lean:267: No sorry markers in the structural layer. The Vessel is fully formalized.
Imscribing/Millennium/Erdos/AdditiveEnergy.lean:88: for `fun`), and six `sorry`s carried the analytic content.
Imscribing/Millennium/Erdos/Collatz_Unified_Closure.lean:8: arithmetic side below is a real, *sans* sorry reduction of the whole conjecture to two
Imscribing/Millennium/Erdos/Collatz_Unified_Closure.lean:13: 1.  ARITHMETIC (CollatzDepthSplit, *sans* sorry, classical triad).  Collatz is reduced to
Imscribing/Millennium/Erdos/Collatz_Unified_Closure.lean:55: /-- **The unified closure.**  Collatz is reduced, *sans* sorry, to no-divergence and
Imscribing/Millennium/Erdos/DifferenceSets_Complete.lean:525: The complete 27-step IGProtocol term, replacing the scaffold `sorry`.
Imscribing/Millennium/Erdos/Problems/Problem0019.lean:28: **2026-08-27, `sorry` promoted to `axiom`.** The tight bound is not a Lean
Imscribing/Millennium/Erdos/Problems/Problem0019.lean:67: An `axiom`, not a `sorry` — see the file header for what that status means
```
- `native_decide` (2171):
```lean
Imscribing/ArsCrossDomain.lean:26: native_decide
Imscribing/ArsCrossDomain.lean:32: native_decide
Imscribing/ArsCrossDomain.lean:38: native_decide
Imscribing/ArsCrossDomain.lean:44: native_decide
Imscribing/ArsCrossDomain.lean:50: native_decide
Imscribing/ArsCrossDomain.lean:56: native_decide
Imscribing/ArsCrossDomain.lean:62: native_decide
Imscribing/ArsCrossDomain.lean:68: native_decide
Imscribing/ArsCrossDomain.lean:74: native_decide
Imscribing/ArsCrossDomain.lean:80: native_decide
Imscribing/ArsCrossDomain.lean:86: native_decide
Imscribing/ArsCrossDomain.lean:92: native_decide
Imscribing/ArsCrossDomain.lean:98: native_decide
Imscribing/ArsCrossDomain.lean:104: native_decide
Imscribing/AtHomeSanguineHomunculus.lean:106: unfold sanguine_vial sanguineBase imscriptionTier; native_decide
Imscribing/AtHomeSanguineHomunculus.lean:109: unfold sanguine_homunculus_sealed sanguineBase imscriptionTier; native_decide
Imscribing/AtHomeSanguineHomunculus.lean:113: unfold sanguine_homunculus_sealed sanguineBase; native_decide
Imscribing/AtHomeSanguineHomunculus.lean:117: unfold sanguine_homunculus_sealed sanguineBase; native_decide
Imscribing/BealDualProof.lean:9: machine-verified via `native_decide`. Open parts of the conjecture
Imscribing/BealDualProof.lean:14: - The structural meet Beal ∧ FLT = expected meet (native_decide)
Imscribing/BealDualProof.lean:16: - ⊙ sharpness: Pythagorean witness for exponent ≤ 2 (native_decide)
Imscribing/BealDualProof.lean:276: native_decide
Imscribing/BealDualProof.lean:379: · native_decide
Imscribing/BealProof/BealDualProof.lean:9: machine-verified via `native_decide`. Open parts of the conjecture
Imscribing/BealProof/BealDualProof.lean:14: - The structural meet Beal ∧ FLT = expected meet (native_decide)
Imscribing/BealProof/BealDualProof.lean:16: - ⊙ sharpness: Pythagorean witness for exponent ≤ 2 (native_decide)
Imscribing/BealProof/BealDualProof.lean:276: native_decide
Imscribing/BealProof/BealDualProof.lean:379: · native_decide
Imscribing/BealProof/BealProof/BealDualProof.lean:9: machine-verified via `native_decide`. Open parts of the conjecture
Imscribing/BealProof/BealProof/BealDualProof.lean:14: - The structural meet Beal ∧ FLT = expected meet (native_decide)
Imscribing/BealProof/BealProof/BealDualProof.lean:16: - ⊙ sharpness: Pythagorean witness for exponent ≤ 2 (native_decide)
Imscribing/BealProof/BealProof/BealDualProof.lean:276: native_decide
Imscribing/BealProof/BealProof/BealDualProof.lean:379: · native_decide
Imscribing/BooksOfJeu.lean:4: -- Lean 4 formalization, machine-verified by native_decide.
Imscribing/BooksOfJeu.lean:112: theorem deeps_count : theTwelveDeeps.length = 12 := by native_decide
Imscribing/BooksOfJeu.lean:121: native_decide
Imscribing/BooksOfJeu.lean:125: native_decide
Imscribing/BooksOfJeu.lean:129: native_decide
Imscribing/BooksOfJeu.lean:131: theorem bruce_codex_phi_c : bruceCodexTuple.crit = monad := by native_decide
Imscribing/BooksOfJeu.lean:132: theorem bruce_baptism_seals_phi_c : bruceBaptismSealsTuple.crit = monad := by native_decide
Imscribing/BooksOfJeu.lean:133: theorem bruce_book1_opening_sub_critical : bruceBook1OpeningTuple.crit = woe := by native_decide
Imscribing/BooksOfJeu.lean:142: native_decide
Imscribing/BooksOfJeu.lean:146: native_decide
Imscribing/BooksOfJeu.lean:151: native_decide
Imscribing/BooksOfJeu.lean:155: native_decide
Imscribing/BooksOfJeu.lean:158: native_decide
Imscribing/BooksOfJeu.lean:163: native_decide
Imscribing/BooksOfJeu.lean:190: theorem baptism_promotions_count : baptismPromotions.length = 2 := by native_decide
Imscribing/BooksOfJeu.lean:194: native_decide
Imscribing/BooksOfJeu.lean:198: native_decide
Imscribing/BooksOfJeu.lean:202: native_decide
Imscribing/BooksOfJeu.lean:214: native_decide
Imscribing/BooksOfJeu.lean:217: native_decide
Imscribing/BooksOfJeu.lean:221: native_decide
Imscribing/BooksOfJeu.lean:225: native_decide
Imscribing/BoundaryOperators.lean:4: -- Lean 4 formalization, machine-verified by native_decide.
Imscribing/BoundaryOperators.lean:284: native_decide
Imscribing/BoundaryOperators.lean:288: native_decide
Imscribing/BoundaryOperators.lean:292: native_decide
Imscribing/BoundaryOperators.lean:296: native_decide
Imscribing/BoundaryOperators.lean:300: native_decide
Imscribing/BoundaryOperators.lean:304: native_decide
Imscribing/BoundaryOperators.lean:311: hammingDistance ch3mpilerTuple serpentrodTuple = 2 := by native_decide
Imscribing/BoundaryOperators.lean:314: hammingDistance ch3mpilerTuple synfinTuple = 1 := by native_decide
Imscribing/BoundaryOperators.lean:317: hammingDistance synfinTuple serpentrodTuple = 3 := by native_decide
Imscribing/BoundaryOperators.lean:320: hammingDistance agentTuple ch3mpilerTuple = 2 := by native_decide
Imscribing/BoundaryOperators.lean:323: hammingDistance clinkL8Tuple agentTuple = 5 := by native_decide
Imscribing/BoundaryOperators.lean:326: hammingDistance clinkL8Tuple serpentrodTuple = 4 := by native_decide
Imscribing/BoundaryOperators.lean:329: hammingDistance igPulseTuple clinkL8Tuple = 8 := by native_decide
Imscribing/BoundaryOperators.lean:332: hammingDistance cetaceanspeakTuple agentTuple = 9 := by native_decide
Imscribing/BoundaryOperators.lean:335: hammingDistance cetaceanspeakTuple clinkL8Tuple = 10 := by native_decide-- Conflict decomposition theorems (single-letter names per Algebra.lean)
Imscribing/BoundaryOperators.lean:339: native_decide
Imscribing/BoundaryOperators.lean:343: native_decide
Imscribing/BoundaryOperators.lean:347: native_decide
Imscribing/BoundaryOperators.lean:351: native_decide
Imscribing/BoundaryOperators.lean:355: native_decide
Imscribing/BoundaryOperators.lean:361: theorem agent_tier : imscriptionTier agentTuple = .O_inf := by native_decide
Imscribing/BoundaryOperators.lean:362: theorem serpentrod_tier : imscriptionTier serpentrodTuple = .O_inf := by native_decide
Imscribing/BoundaryOperators.lean:363: theorem synfin_tier : imscriptionTier synfinTuple = .O_inf := by native_decide
Imscribing/BoundaryOperators.lean:364: theorem ch3mpiler_tier : imscriptionTier ch3mpilerTuple = .O_inf := by native_decide
```
- `kernel_options` (9):
```lean
Imscribing/Biochem/FoldingDistinctions.lean:5: enable_trilattice
Imscribing/Biochem/NativeEnsembleRelease.lean:4: enable_trilattice
Imscribing/Biochem/NativeEnsembleSIC.lean:4: enable_trilattice
Imscribing/Biochem/NativeEnsembleSuccessor.lean:4: enable_trilattice
Imscribing/NS_KernelReentry.lean:4: enable_trilattice
Imscribing/NS_RegularityWitness.lean:7: enable_trilattice
Imscribing/NS_RegularityWitness.lean:322: lines may need adjusting after `enable_trilattice`.
Imscribing/Paraconsistent/TemporalSemantics.lean:5: enable_trilattice
Imscribing/Paraconsistent/TensorFiltration.lean:4: enable_trilattice
```

## GATE_3_CUSTOM_AXIOMS
```lean
(empty)
```

## GATE_3_OPAQUES
```lean
(empty)
```

## GATE_3_UNSAFE_OR_PARTIAL
```lean
(empty)
```

## GATE_4_NONSTD_HITS
```lean
(empty)
```

## GATE_5_TARGET_SIGNATURES
```lean
(empty)
```

## GATE_5_CRITICAL_BODIES_AND_PROBES
```lean
(empty)
```

## File: `lakefile.toml`
```lean
name = "imscribing-lean"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["Imscribing", "NSKernelReentry", "TensorFiltration", "ZetaSICDualFrame", "QuquartMembraneReentry"]

[leanOptions]
pp.unicode.fun = true
relaxedAutoImplicit = false
maxSynthPendingDepth = 3

# Linters off. The build carried 5,152 warnings across 26 linters, which is not
# a signal — it is a wall that hides the one warning that would matter. The
# `weak.` prefix means an option Lean does not recognise is ignored rather than
# fatal, so this survives a toolchain bump.
#
# The mathlib standard set is the bulk of it: longLine, whitespace, emptyLine,
# docString, show, induction, cases, refine, multiGoal, setOption, lambdaSyntax,
# maxHeartbeats, missingEnd, openClassical.
weak.linter.mathlibStandardSet = false

# The rest are core Lean linters, which the set above does not govern.
weak.linter.unusedVariables = false
weak.linter.unusedSimpArgs = false
weak.linter.unusedTactic = false
weak.linter.unreachableTactic = false
weak.linter.unnecessarySimpa = false
weak.linter.unnecessarySeqFocus = false
weak.linter.unusedSectionVars = false
weak.linter.unusedDecidableInType = false
weak.linter.dupNamespace = false
weak.linter.flexible = false

[[require]]
name = "mathlib"
path = ".lake/packages/mathlib"

[[lean_lib]]
name = "Imscribing"
root = "Imscribing"
globs = [
  "Imscribing.NS_Reentry",
  "Imscribing.PolymerTriHodgeSystemTheorem",
  "Imscribing.NS_InjectionField",
  "Imscribing.NS_DifferentialConvention",
  "Imscribing.NS_ResidualExtension",
  "Imscribing.Erdos710_direct_bounds",
  "Imscribing.Erdos710_upper",
  "Imscribing.FractionalHall",
  "Imscribing.PrimeEntryMatching",
  "Imscribing.PrimeFullMatching",
  "Imscribing.PrimeEntryFlow",
  "Imscribing.PrimeWeightedAbel",
  "Imscribing.PrimeThetaBridge",
  "Imscribing.IntegratedZeroSum",
  "Imscribing.PerronFinite",
  "Imscribing.PerronKernelReal",
  "Imscribing.PerronDiagonalIntegral",
  "Imscribing.PerronOffDiagonalBlock",
  "Imscribing.PerronDyadicTail",
  "Imscribing.PerronBuildAll",
  "Imscribing.PerronCompletion",
  "Imscribing.PerronExplicitFormulaAssembly",
  "Imscribing.PerronFiniteInversion",
  "Imscribing.PerronPositiveLimit",
  "Imscribing.PerronChebyshevBridge",
#  "Imscribing.ErdosSzekeres",
  #"Imscribing.Erdos710_lower",
  "Imscribing.Erdos710_unified",
  "Imscribing.Erdos710_asymptotic",
  "Imscribing.Erdos710_asymptotic",
  "Imscribing.Erdos710_unconditional",
  "Imscribing.Erdos710_limit_envelope",
  "Imscribing.Erdos710Construction",
  "Imscribing.Erdos710_smooth_unconditional",
  "Imscribing.Erdos710_smooth_growth",
  "Imscribing.Millennium.Erdos.Problems.Problem0710",
  "Imscribing.Millennium.Erdos.Problems.E710",
  "Imscribing.OrganismKernelOracle",
  "Imscribing.NativeDialetheicOrganism",
  "Imscribing.ImaginaryNumber",
  "Imscribing.YangMills",
  "Imscribing.YangMills.Core",
  "Imscribing.YangMills.CubicHaar4D",
  "Imscribing.YangMills.OSCompletion",
  "Imscribing.YangMills.FeynmanKacAndStrongCoupling",
  "Imscribing.YangMills.Wilson4DOp",
  "Imscribing.YangMills.FeynmanKac",
  "Imscribing.YangMills.StrongCouplingDobrushin",
  "Imscribing.YangMills.StrongCouplingInfVol",
  "Imscribing.YangMills.ContinuumClosure",
  "Imscribing.LeanOnlyMembraneMain",
  "Imscribing.RunDialetheicOrganism",
  "Imscribing.RunOrganismFactor",
  "Imscribing.PublishedNS.SmoothCutoffs",
  "Imscribing.PublishedNS.DiagonalScale",
  "Imscribing.PublishedNS.BorelExtension",
  "Imscribing.PublishedNS.SpatialBorelExtension",
  "Imscribing.PublishedNS.GenericEndpointExtension",
  "Imscribing.NS_RegularityWitness",
  "Imscribing.FalsifierRegister",
  "Imscribing.StrengthenedRegister",
  "Imscribing.CheapB_Control",
  "Imscribing.ExtensionRegister",
  "Imscribing.CancellationNecessity",
  "Imscribing.SeparableNoGo",
  "Imscribing.WitnessedClosure",
  "Imscribing.NativeDomainCancellation",
  "Imscribing.Idempotent15",
  "Imscribing.IdempotentBijection",
  "Imscribing.IdempotentGcd",
  "Imscribing.IdempotentArev",
  "Imscribing.PrimeWells",
  "Imscribing.PrimeWhorlCore",
  "Imscribing.IGProtocol",
  "Imscribing.PrimeWhorlBurau",
  "Imscribing.PrimeWhorlBurauMatrices",
  "Imscribing.PrimeWhorlLiveBraid",
  "Imscribing.PrimeWhorlPaperCarrier",
  "Imscribing.PrimeWhorlWitness",
  "Imscribing.BCReentryBounded",
  "Imscribing.BCReentryNativeAdapter",
  "Imscribing.ReEntryConstructionsMinimal",
  "Imscribing.OntologicalDerivation",
  "Imscribing.OrbitLevels",

  "Imscribing.TrilatticeYM.AssignedModel",
  "Imscribing.TrilatticeYM.Feshbach",
  "Imscribing.TrilatticeYM.FourCubeIntertwiner",
  "Imscribing.TrilatticeYM.Frobenius",
  "Imscribing.TrilatticeYM.MassGapBridge",
  "Imscribing.TrilatticeYM.MultiLinkVacuum",
  "Imscribing.TrilatticeYM.SICChannel",
  "Imscribing.TrilatticeYM.Trilattice",
  "Imscribing.TrilatticeYM.ClosureTransfer",
  "Imscribing.TrilatticeYM.FourCubeIncidence",
  "Imscribing.TrilatticeYM.CatalanRecoupling",
  "Imscribing.TrilatticeYM.GNS_Reconstruction",
  "Imscribing.TrilatticeYM.YM_Closure_Bridge",
  "Imscribing.TrilatticeYM.YM_Duality_Bridge",
  "Imscribing.TrilatticeYM.UnconditionalMassGap",

  "Imscribing.Biochem.PrimaLogicaMechanicalGlut",
  "Imscribing.Biochem.NativePairFoldOperator",
  "Imscribing.Biochem.PrimaLogicaMechanicalGlutAudit",
  "Imscribing.Biochem.PrimaLogicaMechanicalGlutAudit",
  "Imscribing.Biochem.PrimaLogicaResidueGlut",
  "Imscribing.Biochem.NativeOrbitalTransfer",

  "Imscribing.ABC",
  "Imscribing.ABC_Audit",
  "Imscribing.ABC_Witness",
  "Imscribing.ABC_Closure",
  "Imscribing.ABC_PrimeTransport",
  "Imscribing.ABC_Spectral",
  "Imscribing.ABC_Exhaustion",
  "Imscribing.ABC_Certificates",
  "Imscribing.ABC_LogBounds",
  "Imscribing.ABC_SmallCertificate",
  "Imscribing.ABC_Symmetry",
  "Imscribing.ABC_Window32_E1_10",
  "Imscribing.ABC_ScaleClosure",
  "Imscribing.ABC_ScaleChain",
  "Imscribing.ABC_AsymptoticClosure",
  "Imscribing.ABC_TailRegime",
  "Imscribing.ABC_IUTTClosure",
  "Imscribing.ABC_IUTTAsymptotic",
  "Imscribing.ABC_Measurement",
  "Imscribing.ABC_MeasurementChain",
  "Imscribing.ABC_MeasurementCompatibility",
  "Imscribing.ABC_MeasurementStream",
  "Imscribing.FullyNestedFactorMachine",
  "Imscribing.ABC_Champions",
  "Imscribing.ABC_ChampionNineBounds",
  "Imscribing.ABC_ChampionTraceNine",
  "Imscribing.ABC_NativeChampions",
  "Imscribing.ABC_ThetaTransport",
  "Imscribing.ABC_Window70_FromOS_Certs1",
  "Imscribing.ABC_Window70_FromOS_Certs2",
  "Imscribing.ABC_Window70_FromOS_Certs3",
  "Imscribing.ABC_Window70_FromOS_Certs4",
  "Imscribing.ABC_Window70_FromOS_Certs5",
  "Imscribing.ABC_Window70_FromOS_Certs6",
  "Imscribing.ABC_Window70_FromOS_Certs7",
  "Imscribing.ABC_Window70_FromOS_Certs8",
  "Imscribing.ABC_Window70_FromOS_Samples1",
  "Imscribing.ABC_Window70_FromOS_Samples2",
  "Imscribing.ABC_Window70_FromOS_Samples3",
  "Imscribing.ABC_Window70_FromOS_Samples4",
  "Imscribing.ABC_Window70_FromOS_Samples5",
  "Imscribing.ABC_Window70_FromOS_Samples6",
  "Imscribing.ABC_Window70_FromOS_Samples7",
  "Imscribing.ABC_Window70_FromOS_Samples8",
  "Imscribing.ABC_Window70_FromOS_Samples9",
  "Imscribing.ABC_Window70_FromOS_Samples10",
  "Imscribing.BealProof",
  "Imscribing.MillenniumParaconsistent",
  "Imscribing.perfect_cuboid",
  "Imscribing.ABC_Window70_FromOS",
  "Imscribing.IUTT",
  "Imscribing.IUTT_Audit",
  "Imscribing.FoldVerdict",
  "Imscribing.HornTorusBraid",
  "Imscribing.MachHolonomy",
  "Imscribing.CosmicHolonomy",
  "Imscribing.OuroboricHolomorphicAutomeshedWindingSpectrum",
  "Imscribing.RGEquations",
  "Imscribing.Primitives.Core",
  "Imscribing.VoxResident",
  "Imscribing.VoxResidentGrammar",
  "Imscribing.VoxReconcile",
  "Imscribing.Stage171_180",
  "Imscribing.Stage301_315",
  "Imscribing.Stage301_315",
  "Imscribing.hbar_angular_momentum",
  "Imscribing.Feynman_Sprinkler",
  "Imscribing.rb_recoil_alpha",
  "Imscribing.cs_recoil_alpha",
  "Imscribing.fine_structure_constant_l9",
  "Imscribing.gravity_standard_model_unification",
  "Imscribing.GravityOrganism89",
  "Imscribing.OrbitFixedPoint89",
  "Imscribing.OrbitFixedPoint89Global",
  "Imscribing.GoldbachCLINK",
  "Imscribing.OrbitFixedPoint89Window",
  "Imscribing.OrbitFixedPoint98",
  "Imscribing.SICZetaLemniscate",
  "Imscribing.gravity_standard_model_unification_math",
  "Imscribing.HbarAngularMomentumMath",
  "Imscribing.CircumPunctum",
  "Imscribing.GodelCompleteness",
  "Imscribing.GodelCompletenessAudit",
  "Imscribing.GodelOntological",
  "Imscribing.SHIABOperator",
  #"Imscribing.AxiomAudit",
  "Imscribing.Millennium.WhorlSICTransport",

  "Imscribing.Primitives.Types.PrimitiveTypeAdo",
  "Imscribing.Primitives.Types.PrimitiveTypeAge",
  "Imscribing.Primitives.Types.PrimitiveTypeAh",
  "Imscribing.Primitives.Types.PrimitiveTypeAir",
  "Imscribing.Primitives.Types.PrimitiveTypeAre",
  "Imscribing.Primitives.Types.PrimitiveTypeArray",
  "Imscribing.Primitives.Types.PrimitiveTypeAsh",
  "Imscribing.Primitives.Types.PrimitiveTypeAwe",
  "Imscribing.Primitives.Types.PrimitiveTypeBib",
  "Imscribing.Primitives.Types.PrimitiveTypeChurch",
  "Imscribing.Primitives.Types.PrimitiveTypeDead",
  "Imscribing.Primitives.Types.PrimitiveTypeEar",
  "Imscribing.Primitives.Types.PrimitiveTypeEat",
  "Imscribing.Primitives.Types.PrimitiveTypeEgg",
  "Imscribing.Primitives.Types.PrimitiveTypeErr",
  "Imscribing.Primitives.Types.PrimitiveTypeFee",
  "Imscribing.Primitives.Types.PrimitiveTypeGag",
  "Imscribing.Primitives.Types.PrimitiveTypeHaHa",
  "Imscribing.Primitives.Types.PrimitiveTypeHung",
  "Imscribing.Primitives.Types.PrimitiveTypeIan",
  "Imscribing.Primitives.Types.PrimitiveTypeIce",
  "Imscribing.Primitives.Types.PrimitiveTypeIf",
  "Imscribing.Primitives.Types.PrimitiveTypeJudge",
  "Imscribing.Primitives.Types.PrimitiveTypeKick",
  "Imscribing.Primitives.Types.PrimitiveTypeLoll",
  "Imscribing.Primitives.Types.PrimitiveTypeMeasure",
  "Imscribing.Primitives.Types.PrimitiveTypeMime",
  "Imscribing.Primitives.Types.PrimitiveTypeMonad",
  "Imscribing.Primitives.Types.PrimitiveTypeNun",
  "Imscribing.Primitives.Types.PrimitiveTypeOak",
  "Imscribing.Primitives.Types.PrimitiveTypeOil",
  "Imscribing.Primitives.Types.PrimitiveTypeOn",
  "Imscribing.Primitives.Types.PrimitiveTypeOoze",
  "Imscribing.Primitives.Types.PrimitiveTypeOr",
  "Imscribing.Primitives.Types.PrimitiveTypeOut",
  "Imscribing.Primitives.Types.PrimitiveTypePeep",
  "Imscribing.Primitives.Types.PrimitiveTypeRoar",
  "Imscribing.Primitives.Types.PrimitiveTypeSo",
  "Imscribing.Primitives.Types.PrimitiveTypeSure",
  "Imscribing.Primitives.Types.PrimitiveTypeThey",
  "Imscribing.Primitives.Types.PrimitiveTypeThigh",
  "Imscribing.Primitives.Types.PrimitiveTypeTot",
  "Imscribing.Primitives.Types.PrimitiveTypeUp",
  "Imscribing.Primitives.Types.PrimitiveTypeVow",
  "Imscribing.Primitives.Types.PrimitiveTypeWoe",
  "Imscribing.Primitives.Types.PrimitiveTypeWool",
  "Imscribing.Primitives.Types.PrimitiveTypeYea",
  "Imscribing.Primitives.Types.PrimitiveTypeYew",
  "Imscribing.Primitives.Types.PrimitiveTypeZoo",

  "Imscribing.Primitives.AlchemicalIdentity",
  "Imscribing.Primitives.ScrollInvariant",
  
  "Imscribing.Primitives.OPN_2adic",
  "Imscribing.Primitives.BSD_2adic",
  "Imscribing.Primitives.Imscription",
  "Imscribing.SchwingerReentry",
  "Imscribing.Primitives.TierCrossing",
  "Imscribing.Primitives.Crystal",
  "Imscribing.Primitives.CLU",
  "Imscribing.Primitives.CLUCircumPunctum",
  "Imscribing.Primitives.EML",
  "Imscribing.Primitives.Catalog",
  "Imscribing.Primitives.Lattice",
  "Imscribing.GeneticCode",
  "Imscribing.GeneToProtein",
  "Imscribing.Consciousness",
  "Imscribing.AgentSelf",
  "Imscribing.Algebra",
  "Imscribing.SixCoeffFrobenius",
  "Imscribing.RotatOpOpcode",
  "Imscribing.AuditBSD",

  "Imscribing.Millennium.TrilatticeBSD",
  "Imscribing.Millennium.TrilatticeBSD11a1Global",
  "Imscribing.Millennium.TrilatticeBSDCoreProofs",
  "Imscribing.Millennium.TrilatticeBSD11a1Fourier",
  "Imscribing.Millennium.TrilatticeBSDResolution",
  "Imscribing.Millennium.TrilatticeBSDUnconditional",
  "Imscribing.Millennium.TrilatticeBSD11a1Analytic",
  "Imscribing.Millennium.TrilatticeBSDArithmetic",
  "Imscribing.Millennium.RohoncCodexBraiding",
  "Imscribing.Millennium.RohoncCodexJarlskog",
  "Imscribing.Millennium.ConventionalDelta",
  "Imscribing.DecompositionTable",
  "Imscribing.Millennium.RH",
  "Imscribing.Millennium.RH_ABC_ThetaBridge",
  "Imscribing.Millennium.RiemannSIC",
  "Imscribing.Millennium.RiemannSIC_FullProof",
  "Imscribing.Millennium.YM",
  "Imscribing.Millennium.YM_ABC_ThetaBridge",
  "Imscribing.Millennium.BiochemicalMassGapUnification",
  "Imscribing.Millennium.Hodge",
  "Imscribing.Millennium.Hodge_ABC_ThetaBridge",
  "Imscribing.Millennium.NS",
  "Imscribing.Millennium.NS_ABC_ThetaBridge",
  "Imscribing.Millennium.HornTorusGeometry",
  "Imscribing.Millennium.PvsNP",
  "Imscribing.Millennium.PvsNP_Structural",
  "Imscribing.Millennium.PvsNP_Certificates",
  "Imscribing.Millennium.PvsNP_Resolution",
  "Imscribing.Millennium.Hodge_Resolution",
  "Imscribing.Millennium.RH_Resolution",
  "Imscribing.Millennium.OPN",
  "Imscribing.Millennium.OPN_ABC_ThetaBridge",
  "Imscribing.Millennium.OPN_PsiGraph",
  "Imscribing.Millennium.BSD",
  "Imscribing.Millennium.Goldbach_ABC_ThetaBridge",
  "Imscribing.Millennium.GrammarDualFrameSynthesis",
  "Imscribing.Millennium.BSD_ABC_ThetaBridge",
  "Imscribing.Millennium.Thresholds",
  "Imscribing.Millennium.ThresholdFrobenius",
  "Imscribing.Millennium.UnifiedForcing",
  "Imscribing.Millennium.IGThresholdAnalysis",
  "Imscribing.Millennium.GeneralizedPipeline",
  "Imscribing.Millennium.PrimitiveBridge",
  "Imscribing.Millennium.FrobeniusStructure",
  "Imscribing.Millennium.E8G2_Vessel",
  "Imscribing.Millennium.E8G2_Vessel_Witnesses",
  "Imscribing.Millennium.Unsolved",
  "Imscribing.Millennium.Erdos.Base",
  "Imscribing.Millennium.Erdos.CollatzDepthSplit",
  "Imscribing.Millennium.Erdos.CollatzAmplitudeCocycle",
  "Imscribing.Millennium.Erdos.CollatzAmplitudeRefinement",
  "Imscribing.Millennium.Erdos.UniformHypergraphDensity",
  "Imscribing.Millennium.Erdos.Collatz_Unified_Closure",
  "Imscribing.Millennium.Erdos.Collatz_Escape_Measure",
  "Imscribing.Millennium.Erdos.ErdosTuranAP",
  "Imscribing.Millennium.Erdos.AntiRamseyOddCycles",
  "Imscribing.Millennium.Erdos.SubgroupOrders",
  "Imscribing.Millennium.Erdos.ErdosKacInterval",
  "Imscribing.Millennium.Erdos.RamseyAsymptotics",
  "Imscribing.Millennium.Erdos.PolynomAsymptotics",
  "Imscribing.Millennium.Erdos.UnitDistance",
  "Imscribing.Millennium.Erdos.DifferenceSets",
  "Imscribing.Millennium.Erdos.PomeranceSDR",
  "Imscribing.Millennium.Erdos.TrianglePartition",
  "Imscribing.Millennium.Erdos.SumsetAvoidingAP",
  "Imscribing.Millennium.Erdos.BinomialGCD",
  "Imscribing.Millennium.Erdos.ChromaticOddCycle",
  "Imscribing.Millennium.Erdos.MonochromaticOddCycle",
  "Imscribing.Millennium.Erdos.SchutteTournament",
  "Imscribing.Millennium.Erdos.SchutteTClose",
  "Imscribing.Millennium.Erdos.SidonCounting",
  "Imscribing.Millennium.Erdos.RatioSetSharp",
  "Imscribing.Millennium.Erdos.SquarefreePlusPowerOfTwo",
  "Imscribing.Millennium.Erdos.StrausGreedyFamily",
  "Imscribing.Millennium.Erdos.StrausBooleanCore",
  "Imscribing.Millennium.ErdosProblems",
  "Imscribing.Millennium.Erdos.Problems.Problem0001",
  "Imscribing.Millennium.Erdos.Problems.Problem0006",
  "Imscribing.Millennium.Erdos.Problems.Problem0099",
  "Imscribing.Millennium.Erdos.Problems.Problem0040",
  "Imscribing.Millennium.Erdos.Problems.ProblemWitnesses",
  "Imscribing.Millennium.Erdos.Problems.Problem0003",
  "Imscribing.Millennium.Erdos.Problems.Problem0019",
  "Imscribing.Millennium.Erdos.Problems.Problem0021",
  "Imscribing.Millennium.Erdos.Problems.Problem0028",
  "Imscribing.Classical.ErdosTuranParitySIC",
  "Imscribing.Millennium.Erdos.Problem0028HornWhorlSIC",
  "Imscribing.Millennium.Erdos.Problems.Problem0041",
  "Imscribing.Millennium.Erdos.Problems.Problem0083",
  "Imscribing.Millennium.Erdos.Problems.Problem0500",
  "Imscribing.Millennium.Erdos.Problems.Problem0564",
  "Imscribing.Millennium.Erdos.Problems.Problem0593",
  "Imscribing.Millennium.Erdos.Problems.Problem1135",
  "Imscribing.Millennium.Erdos.Collatz_Proof_Skeleton",
  "Imscribing.Millennium.Erdos.APFreeReduction",
  "Imscribing.Millennium.Erdos.AdditiveEnergy",
  "Imscribing.Millennium.EntropyAsGlutPersistence",
  "Imscribing.MoDoT.ManuscriptSpine",
  "Imscribing.Millennium.DualLinkVessel",
  "Imscribing.Nuclear.IslandOfStability",
  "Imscribing.Quantum.OVM",
  "Imscribing.Millennium.OVMCatalog",
  "Imscribing.Quantum.OVMTaxonomy",
  "Imscribing.Quantum.GrammarPOVM",
  "Imscribing.Quantum.FrobeniusDualPOVM",
  "Imscribing.Quantum.ExcitedStates",
  "Imscribing.Quantum.FibonacciAnyon",
  "Imscribing.NumberTheory.TwoThreeSierpinski",
  "Imscribing.NumberTheory.HnGcdTheorem",
  "Imscribing.NumberTheory.PrattCertificateMonad",
  "Imscribing.NumberTheory.PrattStratification",
  "Imscribing.NumberTheory.StarkSunitD2048",
  "Imscribing.NumberTheory.GrammarStarkCorrespondence",
  "Imscribing.NumberTheory.GeneralizedStarkCorrespondence",
  "Imscribing.Millennium.StandardModelFromGrammar",
  "Imscribing.Millennium.SemanticBranchVerifier",
  "Imscribing.Classical.Solitary10",
  "Imscribing.CLU744Bridge",
  "Imscribing.IMASM.BankedWeight",
  "Imscribing.IMASM.OpcodeMapping",
  "Imscribing.IMASM.FrobeniusConnection",
  "Imscribing.IMASM.SplitFuseIdentification",
  "Imscribing.Quantum.WindingLattice",
  "Imscribing.Quantum.GateObstruction",
  "Imscribing.Quantum.PeriodReadout",
  "Imscribing.Quantum.LadderToSphere",
  "Imscribing.Quantum.VoxAudit_LadderToSphere",
  "Imscribing.Classical.SidonRepresentation",
  "Imscribing.Classical.ErdosTuranReduction",
  "Imscribing.Classical.RepresentationParity",
  "Imscribing.Classical.ErdosTuranSmallC",
  "Imscribing.Classical.WindowedBound",
  "Imscribing.Classical.HeckeLandau",
  "Imscribing.Classical.ErdosPropertyP",
  "Imscribing.Classical.RamseyAsymptotics",
  "Imscribing.Classical.TriangleTiling",
  "Imscribing.Classical.HajnalSpecker",
  "Imscribing.Classical.UnitDistanceDiameterOne",
  "Imscribing.Classical.ErdosLaxDivergence",
  "Imscribing.Classical.UnitDistancePhaseTransition",
  "Imscribing.Classical.DifferenceSetSyndetic",
  "Imscribing.Classical.MatchingSDR",
  "Imscribing.Classical.Szemeredi",
  "Imscribing.Classical.BoseChowla",
  #"Imscribing.AxiomAudit", -- disabled 2026-11-16 per Lando
  "Imscribing.Classical.InfiniteSidon",
  "Imscribing.Classical.ErdosTuranBound",
  "Imscribing.Classical.ErdosStrausDecomposition",
  "Imscribing.Classical.APIntersectingFamily",
  "Imscribing.Barriers",
  "Imscribing.Basic",
  "Imscribing.ArsFungiglyphica",
  "Imscribing.ArsAnimaglyphica",
  "Imscribing.ArsCrossDomain",
  "Imscribing.Millennium.PrimitiveConventionalBridge",
  "Imscribing.Millennium.PerfectCuboid",
  "Imscribing.Millennium.PerfectCuboid.DialetheicStatus",
  "Imscribing.Millennium.PerfectCuboid_Descent_Proof",
  "Imscribing.Millennium.PerfectCuboid.PerfectCuboidWitness",
  "Imscribing.Millennium.PerfectCuboid.FactorizationLemma",
  "Imscribing.Millennium.PerfectCuboid.PrerequisiteLemmasL5_L7",
  "Imscribing.Millennium.Beal",
  "Imscribing.Millennium.SIC_POVM_Stark",
  "Imscribing.Millennium.Ring2048_Bridge",
  "Imscribing.Millennium.SIC_POVM_Functor",
  "Imscribing.Millennium.SIC_POVM_ParityGate",
  "Imscribing.Millennium.ZaunerEmbeddingEquivalence",
  "Imscribing.Millennium.ZaunerTransportMap",
  "Imscribing.Millennium.ZaunerUnitaryConstruction",
  "Imscribing.Millennium.SIC_D2048_Unconditional",
  "Imscribing.Millennium.SIC_D2048_A0Stratum",
  "Imscribing.Millennium.SIC_D2048_Moduli",
  "Imscribing.Millennium.SIC_StarkUnit",
  "Imscribing.Millennium.ClinkStarkBridge",
  "Imscribing.Millennium.SIC_D4_Frame",
  "Imscribing.Millennium.BridgeRepReduction",
  "Imscribing.Millennium.Ob3ectStarkTranslation",
  "Imscribing.Millennium.UnifiedMatch",
  "Imscribing.Millennium.DecompositionCompletion",
  "Imscribing.Millennium.ParaconsistentCompletion",
  "Imscribing.Millennium.SunitBridge",
  "Imscribing.Millennium.D2048StarkIdentities",
  "Imscribing.Millennium.D2048StarkStructure",
  "Imscribing.Millennium.StarkPhaseMoat",
  "Imscribing.Millennium.StarkPhaseRows",
  "Imscribing.Millennium.D2048GeometricRoute",
  "Imscribing.Millennium.D2048UniversalDualFrame",
  "Imscribing.Millennium.BlochHornTorus",
  "Imscribing.Millennium.TrineGeometricSeed",
  "Imscribing.Millennium.UgandaSeed",
  "Imscribing.Millennium.HornPhaseCarrier",
  "Imscribing.Millennium.D2048GeometricPhaseRoute",
  "Imscribing.Millennium.WhorlLift",
  "Imscribing.Millennium.TorusDualFrameD12",
  "Imscribing.Millennium.JanusFaces",
  "Imscribing.Millennium.D12ModuliPoly",
  "Imscribing.Millennium.D2048A0Target",
  "Imscribing.Millennium.NormSieveD2048",
  "Imscribing.Millennium.SpindleDeformation",
  "Imscribing.Millennium.LevelNQuantization",
  "Imscribing.Millennium.MonodromyEigenform",
  "Imscribing.Millennium.SaturationHorizon",
  "Imscribing.Millennium.TwoGabrielHorns",
  "Imscribing.Millennium.LValueBridge",
  "Imscribing.Millennium.SigmaStability",
  "Imscribing.Millennium.WienerKhinchin",
  "Imscribing.Millennium.WKExpand",
  "Imscribing.Millennium.WienerKhinchinFull",
  "Imscribing.Millennium.SIC_D2048_WKBridge",
  "Imscribing.Millennium.SIC_D2048_StarkTheorem",
  "Imscribing.Millennium.SIC_D2048_StarkAbelianity",
  "Imscribing.Millennium.SIC_D2048_StarkGalois",
  "Imscribing.Millennium.SIC_D2048_StarkGaloisAbelian",
  "Imscribing.Millennium.SIC_D2048_StarkGaloisCard",
  "Imscribing.Millennium.SIC_D2048_StarkCharacter",
  "Imscribing.Millennium.SIC_D2048_LPrimeZero",
  "Imscribing.Millennium.BoundaryLog",
  "Imscribing.Millennium.StarkLogRung",
  "Imscribing.Millennium.StarkCharFilter",
  "Imscribing.Millennium.StarkGaussSum",
  "Imscribing.Millennium.LSeriesConv",
  "Imscribing.Millennium.LValOne",
  "Imscribing.Millennium.LFuncDerivZero",
  "Imscribing.Millennium.StarkRungOne",
  "Imscribing.Millennium.StarkRungFour",
  "Imscribing.Millennium.StarkRungFourContinued",
  "Imscribing.Millennium.StarkRungFourGaussSign",
  "Imscribing.Millennium.StarkRungFiveTheta",
  "Imscribing.Millennium.StarkRungFiveAsympt",
  "Imscribing.Millennium.StarkRungFiveDual",
  "Imscribing.Millennium.StarkRungFiveDualLimit",
  "Imscribing.Millennium.StarkClassNumberField",
  "Imscribing.Millennium.StarkClassNumberCertificate",
  "Imscribing.Millennium.StarkClassNumberLink",
  "Imscribing.Millennium.ClinkAlgNumThRealization",
  "Imscribing.Millennium.Stark_Resolution",
  "Imscribing.Millennium.SIC_D16_Moduli",
  "Imscribing.Millennium.SIC_D20_Moduli",
  "Imscribing.Millennium.SIC_Moduli_Report",
  "Imscribing.Millennium.SIC_POVM_DualLinkClosure",
  "Imscribing.Millennium.GrammarUniversalDualFrameSICPOVM",
  "Imscribing.Millennium.GrammarSICPOVM_ZaunerBridge",
  "Imscribing.Millennium.GrammarStructuralAnalysis",
  "Imscribing.Millennium.GrammarMetricDerivation",
  "Imscribing.Millennium.CMPLX_IMGN",
  "Imscribing.Millennium.Suffering",
  "Imscribing.PrimitiveMismatch",
  "Imscribing.Millennium.Zosimos_Stilling",
  "Imscribing.Millennium.WorldReligions",
  "Imscribing.BruceCodex.BooksOfJeu",
  "Imscribing.BruceCodex.UntitledText",
  "Imscribing.Millennium.Collatz",
  "Imscribing.Millennium.ImaginaryNumbers",
  "Imscribing.IGMorphism",
  "Imscribing.ConventionalRegister",
  "Imscribing.GravityFixedPointWinding",
  "Imscribing.IGFunctor",
  "Imscribing.Millennium.EilenbergGanea",
  "Imscribing.Millennium.GrothendieckA",
  "Imscribing.Millennium.GoldbachABC",
  "Imscribing.Millennium.Lefschetz11",
  "Imscribing.Millennium.Manuscript_ZFCt",
  "Imscribing.Millennium.MathProof",
  "Imscribing.Millennium.CompositionRules",
  "Imscribing.ProofTheory",
  "Imscribing.Millennium.SpiderMachine",
  "Imscribing.Millennium.GapCompletion",
  "Imscribing.Millennium.OracleDelphi",
  "Imscribing.Millennium.Lefschetz11_Grammar",
  "Imscribing.Millennium.Hodge_Grammar",
  "Imscribing.Millennium.Hodge_Descent",
  "Imscribing.EulerInvariant",
  "Imscribing.Millennium.YM_GateInhabitants",
  "Imscribing.Millennium.YM_ZFCt_Bridge",
  "Imscribing.Millennium.RH_LeeYang_Bridge",
  "Imscribing.Millennium.NS_ZFCt_Bridge",
  "Imscribing.Millennium.Pkg",
  "Imscribing.Millennium.LeeYang_Xi_Product_Construction",
  "Imscribing.Millennium.RH_GateInhabitants",
  "Imscribing.Millennium.Hodge_GateInhabitants",
  "Imscribing.Millennium.BSD_GateInhabitants",
  "Imscribing.VesselContent",
  "Imscribing.ManuscriptSpine.Questions",
  "Imscribing.ManuscriptSpine.QuestionsExtended",
  "Imscribing.Millennium.YM_Closure",
  "Imscribing.Primitives.LinearOrder",
  "Imscribing.Primitives.SacredVessel",
  "Imscribing.Paraconsistent.Init",
  "Imscribing.Paraconsistent.NonexistenceOfProbability",
  "Imscribing.Paraconsistent.Monism",
  "Imscribing.Paraconsistent.PSystem",
  "Imscribing.Paraconsistent.PSystemGcd",
  "Imscribing.Paraconsistent.BinaryMembrane",
  "Imscribing.Paraconsistent.SpindleGeometry",
  "Imscribing.Paraconsistent.ParadoxFS",
  "Imscribing.Paraconsistent.CrystalScheduler",
  "Imscribing.Paraconsistent.ParaconsistentShell",
  "Imscribing.Paraconsistent.Portal",
  "Imscribing.Paraconsistent.Belnap",
  "Imscribing.Paraconsistent.BelnapSplitFuse",
  "Imscribing.Paraconsistent.SixteenThreeTrilattice",
  "Imscribing.Paraconsistent.SpatialAxesTrilattice",
  "Imscribing.Paraconsistent.DialetheicWitness",
  "Imscribing.Paraconsistent.BelnapAgreement",
  "Imscribing.Paraconsistent.BelnapCarrierAgreement",
  "Imscribing.Paraconsistent.Paradice",
  "Imscribing.Paraconsistent.Betting",
  "Imscribing.Paraconsistent.OrbitalBelnap",
  "Imscribing.Paraconsistent.SuperconductingPhase",
  "Imscribing.Paraconsistent.QuarkBelnap",
  "Imscribing.Paraconsistent.HadronBelnap",
  "Imscribing.Paraconsistent.MajoranaFixed",
  "Imscribing.Paraconsistent.Kernel",
  "Imscribing.Paraconsistent.ParaconsistentAmbient",
  "Imscribing.Paraconsistent.GlueballForces",
  "Imscribing.Paraconsistent.SelfVerification",
  "Imscribing.Paraconsistent.ConsciousKernel",
  "Imscribing.Paraconsistent.SelfVerifyingWASM",
  "Imscribing.Paraconsistent.Main",
  "Imscribing.Paraconsistent.DialetheicAlignment",
  "Imscribing.Paraconsistent.QuantumClassicalInterface",
  "Imscribing.Paraconsistent.QCI_Sequences",
  "Imscribing.Paraconsistent.QCI_PvsNP_Bridge",
  "Imscribing.Paraconsistent.QCI_SICPOVM_Bridge",
  "Imscribing.Paraconsistent.Shor.BelnapModExp",
  "Imscribing.Paraconsistent.Shor.BelnapQFT",
  "Imscribing.Paraconsistent.Shor.FullPipeline",
  "Imscribing.Paraconsistent.Shor.DialetheicOperator",
  "Imscribing.Paraconsistent.Shor.BelnapNFiducial",
  "Imscribing.Paraconsistent.Shor.BelnapWHMultilattice",
  "Imscribing.Paraconsistent.Shor.SIC_Multilattice_Proof",
  "Imscribing.Paraconsistent.Shor.BelnapRing2048",
  "Imscribing.Paraconsistent.Shor.MZIMesh",
  "Imscribing.Paraconsistent.QCI_RH_Bridge",
  "Imscribing.Paraconsistent.QCI_YM_Bridge",
  "Imscribing.Paraconsistent.QCI_nRegister",
  "Imscribing.Paraconsistent.BelnapTemporal",
  "Imscribing.Paraconsistent.TemporalSemantics",
  "Imscribing.Paraconsistent.TemporalSemanticsAudit",
  "Imscribing.Paraconsistent.CombinatoryReentry",
  "Imscribing.Paraconsistent.DivisorReentry",
  "Imscribing.Paraconsistent.DivisorReentryAudit",
  "Imscribing.Paraconsistent.DivisorSICObservation",
  "Imscribing.Paraconsistent.MonadicFrobenius",
  "Imscribing.Paraconsistent.YFixedPointConversion",
  "Imscribing.Paraconsistent.FireLatticeModulus",
  "Imscribing.CLUZetaSICBridge",
  "Imscribing.TierCrossingCLUAxes",
  "Imscribing.CLUClockGranularity",
  "Imscribing.Paraconsistent.CombinatoryReentryAudit",
  "Imscribing.Paraconsistent.CombinatoryFixedPoint",
  "Imscribing.Paraconsistent.CombinatoryFixedPointAudit",
  "Imscribing.Paraconsistent.TrilatticePrograms",
  "Imscribing.Paraconsistent.TrilatticeProgramsAudit",
  "Imscribing.Paraconsistent.CombinatoryFixedPointBounds",
  "Imscribing.Paraconsistent.CombinatoryFixedPointBoundsAudit",
  "Imscribing.Paraconsistent.CombinatoryDynamics",
  "Imscribing.Paraconsistent.DialecticResident",
  "Imscribing.Paraconsistent.CombinatoryDynamicsAudit",
  "Imscribing.Paraconsistent.BelnapCategory",
  "Imscribing.Paraconsistent.MultiAgentBelnap",
  "Imscribing.Paraconsistent.BelnapLL",
  "Imscribing.Paraconsistent.ParaconsistentTopos",
  "Imscribing.Paraconsistent.TupleCodec",
  "Imscribing.Paraconsistent.TernaryTruth",
  "Imscribing.Paraconsistent.QCI_FrobeniusBias",
  "Imscribing.Paraconsistent.FrobeniusFiltration",
  "Imscribing.Paraconsistent.ExoticHadronBelnap",
  "Imscribing.Paraconsistent.NuclearBelnap",
  "Imscribing.Paraconsistent.GaugeBosonBelnap",
  "Imscribing.Paraconsistent.FTLTravel",
  "Imscribing.Paraconsistent.PrimaLogicaNativeExpressivity",
  "Imscribing.Paraconsistent.PrimaLogicaUniversality",

  "Imscribing.Millennium.BSD_Resolution",
  "Imscribing.Millennium.NS_Resolution", "Imscribing.Millennium.NS_Seige",
  "Imscribing.Millennium.ZFCt_Unified_Bridge",
  "Imscribing.Millennium.ParadoxBoot",
  "Imscribing.Millennium.TetractysInit",
  "Imscribing.Millennium.CrystalBoot",
  "Imscribing.BootstrapSequence",
  "Imscribing.SerpentRod",
  "Imscribing.MetaYonedaCollapse",
  "Imscribing.Decomposition",
  "Imscribing.Frobenius",
  "Imscribing.CatalogImmutability",
  "Imscribing.Isomorphisms",
  "Imscribing.SpectralFace",
  "Imscribing.GateOrdering",
  "Imscribing.TimeFixedPoint",
  "Imscribing.TierRefinement",
  "Imscribing.LiarIdempotent",
  "Imscribing.Millennium.Hodge_ThresholdCrossing",
  "Imscribing.Millennium.Hodge_KernelCrossing",
  "Imscribing.Millennium.Hodge_AlgebraicCycleConstruction",
  "Imscribing.Millennium.Hodge_RegulatorSurjectivity",
  "Imscribing.Millennium.RH_Witness",
  "Imscribing.Millennium.RH_ZFCt_Bridge",
  "Imscribing.Millennium.RH_Mathematical_Witness",
  "Imscribing.Millennium.NS_Mathematical_Witness",
  "Imscribing.Millennium.NS_CriticalBound",
  "Imscribing.Millennium.YM_Mathematical_Witness",
  "Imscribing.Millennium.YM_Witness",
  "Imscribing.Millennium.NS_Witness",
  "Imscribing.Millennium.BSD_Witness",
  "Imscribing.Millennium.Hodge_Mathematical_Witness",
  "Imscribing.Millennium.Hodge_Witness",
  "Imscribing.Millennium.PvsNP_Witness",
  "Imscribing.Millennium.OPN_Witness",
  "Imscribing.Millennium.Master_Witness",
  "Imscribing.Millennium.CrossMPPElaboration",
  "Imscribing.Millennium.PerfectCuboid.Bootstrap",
  "Imscribing.Millennium.UniverseRulesets",
  "Imscribing.Millennium.truth",
  "Imscribing.Millennium.GaussSumMonomial",
  "Imscribing.Millennium.SaturationLaw",
  "Imscribing.Millennium.TrineOperatorAlgebra",
  "Imscribing.Millennium.ComplexityUroboraeus",
  "Imscribing.Millennium.CurvatureLieAlgebra",
  "Imscribing.Millennium.Spin10ChiralFock",
  "Imscribing.Millennium.FamilyWeylFrobenius",
  "Imscribing.Millennium.RetractionPolarization",
  "Imscribing.Millennium.NativeWindingSpectrum",
  "Imscribing.Millennium.TwoTrineGearing",
  "Imscribing.Millennium.Spin10Intertwiner",
  "Imscribing.Millennium.StandardModelStabilizer",
  "Imscribing.Millennium.StandardModelThreeFamily",
  "Imscribing.Millennium.TwoTrineGearing",

  "Imscribing.Millennium.FrobeniusUnification",
  "Imscribing.Millennium.BSD_Complete_Witness",
  "Imscribing.Millennium.GrammarBridge",
  "Imscribing.Millennium.BSD_MathBridge",
  "Imscribing.Millennium.BanachMeasure",
  "Imscribing.Millennium.Dixmier",
  "Imscribing.Millennium.JacobianCounterexample",
  "Imscribing.Millennium.TwinPrime",
  "Imscribing.Millennium.LonelyRunner",
  "Imscribing.Millennium.Goldbach",
  "Imscribing.Millennium.HadwigerNelson",
  "Imscribing.Millennium.Cramer",
  "Imscribing.Millennium.PrimordialOoze",
  "Imscribing.Millennium.Cosmogeny",
  "Imscribing.Millennium.GodelResolvedFinal",
  "Imscribing.Millennium.LeanEdificeFull",
  "Imscribing.Millennium.GodelCompletion",
  "Imscribing.Millennium.GodelCompleteSentence",
  "Imscribing.Millennium.Rebis",
  "Imscribing.Millennium.QGUnifiedBridge",
  "Imscribing.Millennium.SMUGTConsummation",
  "Imscribing.Millennium.UnificationConvergence",
  "Imscribing.Millennium.SacredConvergence",
  "Imscribing.Millennium.VoidConsensus",
  "Imscribing.CLINK",
  "Imscribing.CLINK_L9",
  "Imscribing.BoundaryOperators",
  "Imscribing.BooksOfJeu",
  "Imscribing.BotanicalWalkthrough",
  "Imscribing.CollatzOperationalized",
  "Imscribing.CompletingD2048InD12",
  "Imscribing.Paraconsistent.FrobeniusIso",
  "Imscribing.LandoMills",
  "Imscribing.AtHomeSanguineHomunculus",
  "Imscribing.TimeWithinTheStone",
  "Imscribing.PhilosophicalSystem",
  "Imscribing.ObjWitnessVessel",
  "Imscribing.ObjWitnessCosmos",
  "Imscribing.HowNaturalNumbersArise",
  "Imscribing.HowInductionArise",
  "Imscribing.HowProbabilityArise",
  "Imscribing.HowHilbertQMArise",
  "Imscribing.HowDiracEquationArise",
  "Imscribing.OddRingIndex",
  "Imscribing.ParityIndex",
  "Imscribing.Tier2.CLU_GPM",
  "Imscribing.ABCNSReentry",

  "Imscribing.Paraconsistent.FDEAsymptotic",
  "Imscribing.Paraconsistent.QCDColorFrustration",
  "Imscribing.Paraconsistent.LeptonBelnap",
  "Imscribing.Paraconsistent.ElectroweakBelnap",
  "Imscribing.Paraconsistent.QuarkFlavor",
  "Imscribing.Paraconsistent.FlavorMixing",
  "Imscribing.Paraconsistent.NeutrinoOscillation",
  "Imscribing.Paraconsistent.HiggsMechanism",
  "Imscribing.Paraconsistent.StandardModelBelnap",
  "Imscribing.Paraconsistent.PrimaLogicaAudit",
  "Imscribing.Paraconsistent.PrimaLogicaFragments",
  "Imscribing.Paraconsistent.PrimaLogicaWinding",
  "Imscribing.Paraconsistent.PrimaLogicaWork",
  "Imscribing.Paraconsistent.SICInverse",

  "Imscribing.Paraconsistent.GeneralRelativity",
  "Imscribing.Paraconsistent.GravitationalWaves",
  "Imscribing.Paraconsistent.BlackHoleBelnap",
  "Imscribing.Paraconsistent.CosmologyBelnap",
  "Imscribing.Paraconsistent.QuantumGravityBelnap",
  "Imscribing.Paraconsistent.GravityStandardModel",
  "Imscribing.PowerMath.ShavianDefs",
  "Imscribing.Paraconsistent.TenProofs",
  "Imscribing.PowerMath.The1323Theorem",
  "Imscribing.PowerMath.AbundanceTheorem",
  "Imscribing.PowerMath.AndrewsCurtisTheorem",
  "Imscribing.PowerMath.ArtinSTheoremOnPrimitiveRoots",
  "Imscribing.PowerMath.BarnetteSTheorem",
  "Imscribing.PowerMath.BerryTaborTheorem",
  "Imscribing.PowerMath.BorelTheorem",
  "Imscribing.PowerMath.BrennanTheorem",
  "Imscribing.PowerMath.BrocardSTheorem",
  "Imscribing.PowerMath.CasasAlveroTheorem",
  "Imscribing.PowerMath.DadeSTheorem",
  "Imscribing.PowerMath.EilenbergGaneaTheorem",
  "Imscribing.PowerMath.FarrellJonesTheorem",
  "Imscribing.PowerMath.FermatNumberCompositenessTheorem",
  "Imscribing.PowerMath.FugledeSTheorem",
  "Imscribing.PowerMath.HadamardSMaximalDeterminantTheorem",
  "Imscribing.PowerMath.HadamardTheorem",
  "Imscribing.PowerMath.HerzogSchNheimTheorem",
  "Imscribing.PowerMath.HilbertArnoldTheorem",
  "Imscribing.PowerMath.InscribedSquareTheoremToeplitzTheorem",
  "Imscribing.PowerMath.InvariantSubspaceTheorem",
  "Imscribing.PowerMath.JacobsonSTheorem",
  "Imscribing.PowerMath.KTheTheorem",
  "Imscribing.PowerMath.KaplanskySTheorems",
  "Imscribing.PowerMath.LegendreSTheorem",
  "Imscribing.PowerMath.LehmerSTheorem",
  "Imscribing.PowerMath.LonelyRunnerTheorem",
  "Imscribing.PowerMath.MargulisTheorem",
  "Imscribing.PowerMath.MckayTheorem",
  "Imscribing.PowerMath.MlcTheorem",
  "Imscribing.PowerMath.NoThreeInLineTheorem",
  "Imscribing.PowerMath.NovikovTheorem",
  "Imscribing.PowerMath.RokhlinSMultipleMixingTheorem",
  "Imscribing.PowerMath.RotaSBasisTheorem",
  "Imscribing.PowerMath.SendovSTheorem",
  "Imscribing.PowerMath.SerreSTheoremIi",
  "Imscribing.PowerMath.SmoothFourDimensionalPoincarTheorem",
  "Imscribing.PowerMath.SunflowerTheorem",
  "Imscribing.PowerMath.UnionClosedSetsTheorem",
  "Imscribing.PowerMath.WeinsteinTheorem",
  "Imscribing.PowerMath.ZariskiLipmanTheorem",
  "Imscribing.MomonadOS",
  "Imscribing.MomonadOS.SheafEnrichedFrobenius",
  "Imscribing.MomonadOS.AutopoieticConvergence",
  "Imscribing.VitalNecrosis",
  "Imscribing.UsableZeroPointEnergy",
  "Imscribing.IGScaffold",
  "Imscribing.Ob3ects.unified_observers_machine_scaffold",
  "Imscribing.Ob3ects.apply_criticality_absorbing_element_entering_b_scaffold",
  "Imscribing.Ob3ects.classical_non_commutative_complement_to_the_quan_scaffold",
  "Imscribing.Ob3ects.descent_to_stark_unit_bottleneck_for_the_d_19_br_scaffold",
  "Imscribing.Ob3ects.enumerate_17_280_000_crystal_eigenstates_as_clas_scaffold",
  "Imscribing.Ob3ects.exact_density_matrix_recovery_with_zero_reconstr_scaffold",
  "Imscribing.Ob3ects.exact_sic_geometry_achieved_with_frame_potential_scaffold",
  "Imscribing.Ob3ects.extract_144_exact_sic_probabilities_from_the_qua_scaffold",
  "Imscribing.Ob3ects.fix_the_density_matrix_tomography_record_as_a_pe_scaffold",
  "Imscribing.Ob3ects.informational_completeness_duality_splitting_d_1_scaffold",
  "Imscribing.Ob3ects.initialize_empty_c_d_hilbert_space_before_basis_scaffold",
  "Imscribing.Ob3ects.seal_the_system_with_the_crystal_constraint_mani_scaffold",
  "Imscribing.Ob3ects.unproven_status_lacking_exact_frobenius_closure_scaffold",
  "Imscribing.Ob3ects.weyl_heisenberg_orbit_generation_for_the_d_12_br_scaffold",
  "Imscribing.Ob3ects.zauner_conjecture_bifurcation_splitting_general_scaffold",
  "Imscribing.Ob3ects.zauner_fiducial_scaffold",
  "Imscribing.Ob3ects.tomographic_injection_scaffold",
  "Imscribing.Ob3ects.categorical_join_scaffold",
  "Imscribing.Ob3ects.sic_povm_functor_scaffold",

  "Imscribing.Ob3ects.the_axiomatized_existence_of_a_d_12_weyl_heisenb_scaffold",
  "Imscribing.Ob3ects.the_yang_mills_mass_gap_closing_under_u10_with_g_scaffold",
  "Imscribing.Ob3ects.the_vacuously_satisfied_navier_stokes_criticalit_scaffold",
  "Imscribing.Ob3ects.the_unclosed_riemann_hypothesis_gate_universe_la_scaffold",
  "Imscribing.Ob3ects.the_unclosed_p_versus_np_separation_lacking_a_st_scaffold",
  "Imscribing.Ob3ects.the_voynich_manuscript_as_a_universal_engine_wit_scaffold",
  "Imscribing.Ob3ects.the_rongorongo_corpus_at_structural_distance_d_1_scaffold",
  "Imscribing.Ob3ects.the_bruce_codex_tensor_bottleneck_at_parity_its_scaffold",

  "Imscribing.Ob3ects.the_yang_mills_mass_gap_reaching_idempotent_term_scaffold",
  "Imscribing.Ob3ects.the_riemann_hypothesis_failing_to_reach_idempote_scaffold",
  "Imscribing.Ob3ects.the_navier_stokes_criticality_type_gate_blocked_scaffold",
  "Imscribing.Ob3ects.the_p_versus_np_separation_gate_blocked_under_al_scaffold",
  "Imscribing.Ob3ects.the_structurally_closed_birch_swinnerton_dyer_cl_scaffold",
  "Imscribing.Ob3ects.the_structurally_closed_hodge_conjecture_clay_ty_scaffold",
  "Imscribing.Ob3ects.the_d_12_sic_fiducial_known_only_as_a_complex128_scaffold",
  "Imscribing.Ob3ects.the_witness_vessel_protocol_culminates_in_a_tran_scaffold",
  "Imscribing.Ob3ects.the_zeros_of_s_correspond_to_the_eigenvalues_of_abe3fc55_scaffold",
  "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticContradiction",
  "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticGraphs",
  "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticHierarchy",
  "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticSequence",
  "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticVariance",
  "Imscribing.OAI.Geometry.PinnedDistances.BoundedContradiction",
  "Imscribing.OAI.Geometry.PinnedDistances.BoundedRates",
  "Imscribing.OAI.Geometry.PinnedDistances.ChartLimits",
  "Imscribing.OAI.Geometry.PinnedDistances.ConditionalIntegral",
  "Imscribing.OAI.Geometry.PinnedDistances.CutApproximation",
  "Imscribing.OAI.Geometry.PinnedDistances.CutGeometry",
  "Imscribing.OAI.Geometry.PinnedDistances.EmpiricalCompactness",
  "Imscribing.OAI.Geometry.PinnedDistances.EnergyLaw",
  "Imscribing.OAI.Geometry.PinnedDistances.ExtremalCore",
  "Imscribing.OAI.Geometry.PinnedDistances.ExtremalFractions",
  "Imscribing.OAI.Geometry.PinnedDistances.FiberOverlap",
  "Imscribing.OAI.Geometry.PinnedDistances.FiberTransport",
  "Imscribing.OAI.Geometry.PinnedDistances.FiniteLaw",
  "Imscribing.OAI.Geometry.PinnedDistances.FiniteMixtures",
  "Imscribing.OAI.Geometry.PinnedDistances.FiniteObstruction",
  "Imscribing.OAI.Geometry.PinnedDistances.GlobalOverlap",
  "Imscribing.OAI.Geometry.PinnedDistances.GlobalPotentials",
  "Imscribing.OAI.Geometry.PinnedDistances.GridBounds",
  "Imscribing.OAI.Geometry.PinnedDistances.Hierarchy",
  "Imscribing.OAI.Geometry.PinnedDistances.IncomingFibers",
  "Imscribing.OAI.Geometry.PinnedDistances.LimitObstruction",
  "Imscribing.OAI.Geometry.PinnedDistances.LogBounds",
  "Imscribing.OAI.Geometry.PinnedDistances.Main",
  "Imscribing.OAI.Geometry.PinnedDistances.MeasureLimits",
  "Imscribing.OAI.Geometry.PinnedDistances.MinPotentials",
  "Imscribing.OAI.Geometry.PinnedDistances.MixtureLaw",
  "Imscribing.OAI.Geometry.PinnedDistances.MobiusObstruction",
  "Imscribing.OAI.Geometry.PinnedDistances.Model",
  "Imscribing.OAI.Geometry.PinnedDistances.NormalizedGraphs",
  "Imscribing.OAI.Geometry.PinnedDistances.OverlapRates",
  "Imscribing.OAI.Geometry.PinnedDistances.PartitionIntegrals",
  "Imscribing.OAI.Geometry.PinnedDistances.Pins",
  "Imscribing.OAI.Geometry.PinnedDistances.ProductFormula",
  "Imscribing.OAI.Geometry.PinnedDistances.ProductLimits",
  "Imscribing.OAI.Geometry.PinnedDistances.RandomGrids",
  "Imscribing.OAI.Geometry.PinnedDistances.SmallCells",
  "Imscribing.OAI.Geometry.PinnedDistances.TreeContradiction",
  "Imscribing.OAI.Geometry.PinnedDistances.TreeTransport",
  "Imscribing.OAI.Geometry.PinnedDistances.UnboundedContradiction",
  "Imscribing.OAI.Geometry.PinnedDistances.UniformCore",
  "Imscribing.OAI.Geometry.PinnedDistances.Variance",
  "Imscribing.OAI.Geometry.PinnedDistances.VarianceRates",
  "Imscribing.OAI.Geometry.PinnedDistances.WeightedSelection",

  "Imscribing.Millennium.ClayCanonicalTuples",
  "Imscribing.Millennium.CanonicalOrdinalFaithfulness",
  "Imscribing.Millennium.SIC_D12_ComputableCyclotomic",
  "Imscribing.Millennium.SIC_D12_QuadraticTower",
  "Imscribing.Millennium.SIC_D12_NumberField",
  "Imscribing.Millennium.SIC_D12_Field48Test",
  "Imscribing.Millennium.SIC_D12_Field288Test",
  "Imscribing.Millennium.SIC_D12_RayTower",
  "Imscribing.Millennium.SIC_D12_RayCubic",
  "Imscribing.Millennium.SIC_D12_RayCubicNF",
  "Imscribing.Millennium.SIC_D12_SymmetricModuli",
  "Imscribing.Millennium.SIC_D12_Norm",
  "Imscribing.Millennium.SIC_D12_Equiangularity",
  "Imscribing.Millennium.SIC_D12_MagnitudeClasses",
  "Imscribing.Millennium.SIC_D12_ExistenceRing",
  "Imscribing.Millennium.SIC_D12_Embedding",
  "Imscribing.Millennium.VAE_Vita_SIC_POVM_Bridge",
  "Imscribing.Millennium.VAE_Vita_Unify",
  "Imscribing.Millennium.VAE_Vita_Port",
  "Imscribing.Millennium.VAE_Vita_ManuscriptSpine",
  "Imscribing.Millennium.SIC_D12_WitnessVessel",
  "Imscribing.Millennium.Clay_WitnessedClosure",
  "Imscribing.Millennium.Clay_UnclosedResistance",
  "Imscribing.Millennium.ClayCandidateTuples",
  "Imscribing.Millennium.ClayCandidateProfile",
  "Imscribing.Millennium.Clay_TransportedClosure",

  "Imscribing.Millennium.MacrocyclicClosure",
  "Imscribing.Millennium.FieldTheoreticMacrocycle",
  "Imscribing.Millennium.AlchemicalHermeticUniverse",
  "Imscribing.Millennium.DialetheicUniverse",
  "Imscribing.Millennium.GodelCompleteUniverse",
  "Imscribing.Millennium.WormwoodRevelation",
  "Imscribing.Millennium.A1A2CoptMacrocycle",
  "Imscribing.Millennium.Macrocycle107_1135_713",
  "Imscribing.Coagula.Polymer",
  "Imscribing.LiminalSpaces",

  "Imscribing.Millennium.ContinuumMacrocycle",
  "Imscribing.Millennium.Chema",
  "Imscribing.Millennium.DarkEnergy",

  "Imscribing.Millennium.HornTorusEmission",
  "Imscribing.Millennium.HornTorusModularForm",
  "Imscribing.Millennium.SICFlavorPartition",
  "Imscribing.Millennium.Z7StructureConstants",
  "Imscribing.Millennium.HolonomyWinding",
  "Imscribing.Millennium.PerfectCuboid.DescentTheorem",
"Imscribing.Millennium.PerfectCuboid.DescentOperator",
  "Imscribing.Millennium.PerfectCuboid.CaseC",
  "Imscribing.Millennium.PerfectCuboid.CaseC_Attempt",
  "Imscribing.at_home_zpe_scaffold",
  "Imscribing.Agricola",
  "Imscribing.BasilValentine",
  "Imscribing.CirculatumMinus",
  "Imscribing.ColoursGreatWork",
  "Imscribing.EudoxusSixKeys",
  "Imscribing.FrancisBacon",
  "Imscribing.FrancisBaconGold",
  "Imscribing.JohnFrench",
  "Imscribing.Quersitanus",
  "Imscribing.Urbigerus",
  "Imscribing.AutopoieticConvergence_UPDATED",
  "Imscribing.HermeticVesselPolymer",
  "Imscribing.IG_Algebra",
  "Imscribing.Millennium.SIC_POVM_Stark_Ob3ect",
  "Imscribing.Millennium.SumsetImprovedBounds",
  "Imscribing.Millennium.SumsetNo3AP",
  "Imscribing.NumberTheory.PrattOb3ectProtocol",
  "Imscribing.NumberTheory.ErdosStrausProof",
  "Imscribing.Classical.ErdosProblem16",
  "Imscribing.Millennium.ErdosFormalize",
  "Imscribing.Millennium.ErdosFormalize2",
  "Imscribing.Millennium.ErdosFormalize3",
  "Imscribing.Paraconsistent.Paraconsistent",
  "Imscribing.Paraconsistent.ParaconsistentFrobeniusClosure",
  "Imscribing.Paraconsistent.ClassicalRestriction",
  "Imscribing.Paraconsistent.DeMorganBooleanCentre",
  "Imscribing.Paraconsistent.SixteenThreeTorus",
  "Imscribing.Paraconsistent.SixteenThreeTorusKnot",
  "Imscribing.TheGrammarAppliedToTheGrammar",
  "Imscribing.VaeVitaScaffold",
  "Imscribing.Millennium.PMNSFullDerivation",
  "Imscribing.Millennium.OmegaCorrClosure",
  "Imscribing.Millennium.SevenFortyFourDecomposition",
  "Imscribing.Millennium.CKMFullDerivation",
  "Imscribing.Millennium.InflationarySlowRoll",
  "Imscribing.Millennium.StrongCPClosure",
  "Imscribing.Millennium.DimensionfulEmission",
  "Imscribing.Millennium.HubbleConstant",
  "Imscribing.Millennium.FineStructureConstant",
  "Imscribing.Millennium.ProtonElectronMass",
  "Imscribing.Millennium.LeptonMassRatios",
  "Imscribing.Millennium.BosonMassRatios",
  "Imscribing.Millennium.GravitationalCoupling",
  "Imscribing.Millennium.MajoranaPhases",
  "Imscribing.CL9NK_Chain",
  "Imscribing.AFDMC_MBL_Cohomology",
  "Imscribing.Seals",
  "Imscribing.AFDMC_MBL_Cohomology",
  "Imscribing.Seals",

  "Imscribing.B4FactorBootstrap",
  "Imscribing.Paraconsistent.B4Measurement",
  "Imscribing.Millennium.ProofModules.SunflowerProofModule",
  "Imscribing.Millennium.ProofModules.RamseyGap",
  "Imscribing.Millennium.ProofModules.RamseyLimit",
  "Imscribing.Millennium.ProofModules.DistinctDistances",
  "Imscribing.Millennium.ProofModules.ErdosFuchs",
  "Imscribing.Millennium.ProofModules.FurstenbergSarkozy",
  "Imscribing.Millennium.ProofModules.FurstenbergCorrespondence",
  "Imscribing.Millennium.ProofModules.HopfPannwitz",
  "Imscribing.Millennium.ProofModules.SumFreeSets",
  "Imscribing.Millennium.ProofModules.TrianglePartition",
  "Imscribing.Millennium.ProofModules.HypergraphRamsey",
  "Imscribing.Millennium.ProofModules.LCMSieve",
  "Imscribing.Millennium.ProofModules.VerifiedConjectures",

  "Imscribing.MillenniumParaconsistent.ParaconsistentBSD",
  "Imscribing.MillenniumParaconsistent.ParaconsistentHodge",
  "Imscribing.MillenniumParaconsistent.ParaconsistentMaster",
  "Imscribing.MillenniumParaconsistent.ParaconsistentNS",
  "Imscribing.MillenniumParaconsistent.ParaconsistentOPN",
  "Imscribing.MillenniumParaconsistent.ParaconsistentPvsNP",
  "Imscribing.MillenniumParaconsistent.ParaconsistentRH",
  "Imscribing.MillenniumParaconsistent.ParaconsistentYM",

  "Imscribing.Cryptography.OuroboricKeyExchange",

  # The proof lifter. One copy, in the library, so the sweep files import it
  # instead of restating it — every restatement of it was a generation behind.
  "Imscribing.Paraconsistent.IncompletenessClosure",
  "Imscribing.Vox.ProofLift",
  "Imscribing.ReEntryConstructions",
  "Imscribing.Millennium.SourceBraidSquareCollision",
  "Imscribing.Millennium.SourceBraidTapeReturn",
  "Imscribing.Millennium.SourceBraidSICContraction",
  "Imscribing.Millennium.SourceBraidPrimeArmProjection",
  "Imscribing.Millennium.SourceBraidRetainedWinding",
  "Imscribing.Millennium.BraidPeriodDefect",
  "Imscribing.Millennium.ConventionalDecomposition",
  "Imscribing.Millennium.Dixmier_sections_67",
  "Imscribing.Millennium.LeanEdifice",
  "Imscribing.Millennium.ProvenManifolds",
  "Imscribing.Millennium.TorusFrameReadout",
  "Imscribing.Millennium.TorusHeightFrame",
  "Imscribing.Millennium.TorusSourceMetric",
  "Imscribing.Millennium.corollaries_fix",
  "Imscribing.Millennium.LeanFormalization.AntiRamreyC2kp1",
  "Imscribing.Millennium.Erdos.CheckEnvelopeAxioms",
  "Imscribing.Millennium.Erdos.CollatzItem1Eight",
  "Imscribing.Millennium.Erdos.CollatzItem1Meet",
  "Imscribing.Millennium.Erdos.CollatzWordImscription",
  "Imscribing.Millennium.Erdos.DifferenceSets_Complete",
  "Imscribing.Millennium.Erdos.Derivation.Erdos564_Derivation",
  "Imscribing.Millennium.Erdos.collatz_context.CollatzDepthSplit",
  "Imscribing.Millennium.Erdos.attic.CollatzDepthSplit_nemotron_edit",
  "Imscribing.Millennium.Erdos.Problems.Problem0066",
  "Imscribing.Millennium.Erdos.Problems.Problem0074",
  "Imscribing.Millennium.Erdos.Problems.Problem0089",
  "Imscribing.Millennium.Erdos.Problems.Problem0090",
  "Imscribing.Millennium.Erdos.Problems.Problem0092",
  "Imscribing.Millennium.Erdos.Problems.Problem0095",
  "Imscribing.Millennium.Erdos.Problems.Problem0107",
  "Imscribing.Millennium.Erdos.Problems.Problem0113",
  "Imscribing.Millennium.Erdos.Problems.Problem0138",
  "Imscribing.Millennium.Erdos.Problems.Problem0140",
  "Imscribing.Millennium.Erdos.Problems.Problem0143",
  "Imscribing.Millennium.Erdos.Problems.Problem0146",
  "Imscribing.Millennium.Erdos.Problems.Problem0147",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.Main",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.Basic",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.Conflict",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.Core",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.Regularization",
  "Imscribing.Millennium.Erdos.Proofs.Janzer147.ColoredGraph",
  "Imscribing.Millennium.Erdos.Problems.Problem0161",
  "Imscribing.Millennium.Erdos.Problems.Problem0220",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Main",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Basic",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.CompatibleFundamental",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.CompatibleModel",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.CompatiblePrimeCoordinate",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.CompatibleStateEquiv",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.ConcreteGaps",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Fourier",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Fundamental",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.LargePrime",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Mertens",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.MomentEnergy",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.MomentExpansion",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.ProductParseval",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.SmallMoment",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.SmoothRough",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.SupportAssembly",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.SupportFactor",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Support.BasicEstimates",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Support.IntegralRPow",
  "Imscribing.Millennium.Erdos.Proofs.MontgomeryVaughan220.Support.Misc",
  "Imscribing.Millennium.Erdos.Problems.Problem0601",
  "Imscribing.Millennium.Erdos.Problems.Problem0604",
  "Imscribing.Millennium.Erdos.Problems.Problem0712",
  "Imscribing.Millennium.Erdos.Problems.Problem0713",
  "Imscribing.BealDualProof",
  "Imscribing.CLINK_L8_Bridge",
  "Imscribing.DerivedNonCommutativeMotivicCohomology",
  "Imscribing.DialectProductTransport",
  "Imscribing.DoubleRamifiedDysonAlgebra",
  "Imscribing.ErdosStrausDecomposition",
  "Imscribing.FalsifiabilityScaffold",
  "Imscribing.FieldTheoreticMacrocycle",
  "Imscribing.FramedDepositRegion",
  "Imscribing.G_Lattice",
  "Imscribing.GrammarBridge",
  "Imscribing.HolonomicQuasiErgodicQuantale",
  "Imscribing.HomogeneousCriticalBroadcast",
  "Imscribing.IG_NestedReentries",
  "Imscribing.Mechane",
  "Imscribing.ParakernelScaffold",
  "Imscribing.PeriFractalAnyonicQuantale",
  "Imscribing.PrimeWhorlTheory",
  "Imscribing.RZ7GroupAlgebra",
  "Imscribing.RamifiedVonNeumannQuantale",
  "Imscribing.Rosarium_20Step_Ladder",
  "Imscribing.ThreeBodyNestedDecomposition",
  "Imscribing.TransfiniteCriticalBraidGroupoidScaffold",
  "Imscribing.TransfiniteCriticalLatticeBraidGroupoids",
  "Imscribing.TripleRamifiedOuroboricQuantale",
  "Imscribing.btc_secret_key_oneshot_operator",
  "Imscribing.cuboid_lift",
  "Imscribing.Classical.descent_7_5",
  "Imscribing.Conjectures.ErdosStrausDecomposition",
  "Imscribing.Paraconsistent.CertifiedModularResidue",
  "Imscribing.Paraconsistent.FalsifiabilityDegenerate",
  "Imscribing.Paraconsistent.IMASM16_3Machine",
  "Imscribing.Paraconsistent.Shor.IG_ParaconsistentCompShor",
  "Imscribing.Quantum.FrameLadderObstruction",
  "Imscribing.Vox.lifts.MachHolonomy",
  "Imscribing.BealProof.Main",
  "Imscribing.BealProof.BealDualProof",
  "Imscribing.BealProof.BealProof.Basic",
  "Imscribing.BealProof.BealProof.BealDualProof",
  "Imscribing.Biochem.DirectionalContactGram",
  "Imscribing.Biochem.FoldingDistinctions",
  "Imscribing.Biochem.JointSurfaceResponse",
  "Imscribing.Biochem.MixedContactGram",
  "Imscribing.Biochem.NativeEnsembleRelease",
  "Imscribing.Biochem.NativeEnsembleSIC",
  "Imscribing.Biochem.NativeEnsembleSuccessor",
  "Imscribing.Biochem.NativeShellComposition",
  "Imscribing.Biochem.OpenCarboxylBoundary",
  "Imscribing.Biochem.PeptideCoordinateBridge",
  "Imscribing.Biochem.PeptideLatticeReentry",
  "Imscribing.Biochem.PeptideSourcePaths",
  "Imscribing.Biochem.PrimaLogicaPredictiveProtocol",
  "Imscribing.Biochem.RetainedReturnClosure",
  "Imscribing.Paraconsistent.NonexistenceOfProbability",
  "Imscribing.Ob3ects.GateCheck.the_primitive_type_called_ear_gate_check",
  "Imscribing.Ob3ects.GateCheck.the_primitive_type_called_out_gate_check",
  "Imscribing.Ob3ects.GateCheck.the_primitive_type_called_tot_gate_check",
  "Imscribing.Erdos3",
  "Imscribing.Erdos3Bridge",
  "Imscribing.Primitives.CLUCircumPunctum",
]

[[lean_lib]]
name = "PinnedDistances"
roots = ["Imscribing.OAI.Geometry.PinnedDistances.BoundedRates", "Imscribing.OAI.Geometry.PinnedDistances.BoundedContradiction", "Imscribing.OAI.Geometry.PinnedDistances.Model", "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticContradiction", "Imscribing.OAI.Geometry.PinnedDistances.FiniteObstruction", "Imscribing.OAI.Geometry.PinnedDistances.MobiusObstruction", "Imscribing.OAI.Geometry.PinnedDistances.GlobalPotentials", "Imscribing.OAI.Geometry.PinnedDistances.Hierarchy", "Imscribing.OAI.Geometry.PinnedDistances.NormalizedGraphs", "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticHierarchy", "Imscribing.OAI.Geometry.PinnedDistances.Main", "Imscribing.OAI.Geometry.PinnedDistances.FiniteMixtures", "Imscribing.OAI.Geometry.PinnedDistances.FiberOverlap", "Imscribing.OAI.Geometry.PinnedDistances.IncomingFibers", "Imscribing.OAI.Geometry.PinnedDistances.OverlapRates", "Imscribing.OAI.Geometry.PinnedDistances.LimitObstruction", "Imscribing.OAI.Geometry.PinnedDistances.ProductFormula", "Imscribing.OAI.Geometry.PinnedDistances.Pins", "Imscribing.OAI.Geometry.PinnedDistances.LogBounds", "Imscribing.OAI.Geometry.PinnedDistances.FiberTransport", "Imscribing.OAI.Geometry.PinnedDistances.MixtureLaw", "Imscribing.OAI.Geometry.PinnedDistances.FiniteLaw", "Imscribing.OAI.Geometry.PinnedDistances.EnergyLaw", "Imscribing.OAI.Geometry.PinnedDistances.VarianceRates", "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticGraphs", "Imscribing.OAI.Geometry.PinnedDistances.ProductLimits", "Imscribing.OAI.Geometry.PinnedDistances.RandomGrids", "Imscribing.OAI.Geometry.PinnedDistances.CutApproximation", "Imscribing.OAI.Geometry.PinnedDistances.ExtremalFractions", "Imscribing.OAI.Geometry.PinnedDistances.ExtremalCore", "Imscribing.OAI.Geometry.PinnedDistances.WeightedSelection", "Imscribing.OAI.Geometry.PinnedDistances.TreeContradiction", "Imscribing.OAI.Geometry.PinnedDistances.SmallCells", "Imscribing.OAI.Geometry.PinnedDistances.PartitionIntegrals", "Imscribing.OAI.Geometry.PinnedDistances.UnboundedContradiction", "Imscribing.OAI.Geometry.PinnedDistances.ConditionalIntegral", "Imscribing.OAI.Geometry.PinnedDistances.Variance", "Imscribing.OAI.Geometry.PinnedDistances.GridBounds", "Imscribing.OAI.Geometry.PinnedDistances.CutGeometry", "Imscribing.OAI.Geometry.PinnedDistances.ChartLimits", "Imscribing.OAI.Geometry.PinnedDistances.GlobalOverlap", "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticSequence", "Imscribing.OAI.Geometry.PinnedDistances.EmpiricalCompactness", "Imscribing.OAI.Geometry.PinnedDistances.MinPotentials", "Imscribing.OAI.Geometry.PinnedDistances.UniformCore", "Imscribing.OAI.Geometry.PinnedDistances.ArithmeticVariance", "Imscribing.OAI.Geometry.PinnedDistances.TreeTransport", "Imscribing.OAI.Geometry.PinnedDistances.MeasureLimits"]

# The prover's scratch modules live in their own library, OUTSIDE the default
# target. The kernel-gated prover writes candidate proofs into them and builds
# them by name; while it works they hold whatever the model just proposed, which
# is usually broken Lean. Inside the `Imscribing` glob that made every prover run
# turn `lake build` red until the file was restored by hand — a red library that
# means nothing, which is worse than no signal. `lake build` now ignores them and
# `lake build Imscribing.Scratch.ProverScratch` still resolves.
[[lean_lib]]
name = "ProverScratch"
roots = ["Imscribing.Scratch.ProverScratch", "Imscribing.Scratch.ProverScratchB"]

# Native declaration modules are checked by the local p4rakernel toolchain.
[[lean_lib]]
name = "NSKernelReentry"
roots = ["Imscribing.NS_KernelReentry", "Imscribing.NS_KernelReentryAudit"]

[[lean_lib]]
name = "TrilatticeYM"
roots = ["Imscribing.TrilatticeYM"]
globs = ["Imscribing.TrilatticeYM.+"]

[[lean_lib]]
name = "TensorFiltration"
roots = ["Imscribing.Paraconsistent.TensorFiltration", "Imscribing.Paraconsistent.TensorFiltrationAudit"]

[[lean_lib]]
name = "ZetaSICDualFrame"
roots = ["Imscribing.Millennium.ZetaSICDualFrame", "Imscribing.Millennium.ZetaSICDualFrameAudit"]

[[lean_lib]]
name = "ThreeBodyAccuracy"
roots = ["Imscribing.Gravity.OrbitAccuracy"]

[[lean_lib]]
name = "QuquartMembraneReentry"
roots = ["Imscribing.Paraconsistent.QuquartMembraneReentry", "Imscribing.Paraconsistent.QuquartMembraneReentryAudit"]

[[lean_exe]]
name = "divisor_reentry"
root = "Imscribing.Paraconsistent.DivisorReentryAudit"

[[lean_exe]]
name = "kernel_bridge"
root = "KernelBridge"

[[lean_exe]]
name = "lean_only_membrane"
root = "LeanOnlyMembraneMain"

[[lean_lib]]
name = "LeanOnlyMembrane"
roots = ["Imscribing.Paraconsistent.LeanOnlyMembrane", "Imscribing.Paraconsistent.MultiplicativeReentry", "Imscribing.Paraconsistent.SourceBoundSplit", "Imscribing.Paraconsistent.SourceBoundSplitLaws", "Imscribing.Paraconsistent.SourceBoundSelection", "Imscribing.Paraconsistent.CongruenceSelection"]

[[lean_lib]]
name = "yang-mills"
globs = [
  "Imscribing.YangMills",
  "Imscribing.YangMills.Core",
  "Imscribing.YangMills.CubicHaar4D",
  "Imscribing.YangMills.OSCompletion",
  "Imscribing.YangMills.FeynmanKacAndStrongCoupling",
  "Imscribing.YangMills.Wilson4DOp",
  "Imscribing.YangMills.FeynmanKac",
  "Imscribing.YangMills.StrongCouplingDobrushin",
  "Imscribing.YangMills.StrongCouplingInfVol",
  "Imscribing.YangMills.ContinuumClosure",
  "Imscribing.YangMills.CanonicalWitness",
  "Imscribing.YangMills.BridgeStatements",
  "Imscribing.YangMills.PlaquetteReflection",
  "Imscribing.YangMills.Dicke",
  "Imscribing.YangMills.UnifiedLattice",
  "Imscribing.YangMills.MassGapInstances",
  "Imscribing.YangMills.GlobalAxioms",
  "Imscribing.YangMills.GappedGaugeSystem",
  "Imscribing.YangMills.ContinuumDecomposition",
  "Imscribing.YangMills.IIDSchwinger",
  "Imscribing.YangMills.IIDWilsonLimit",
  "Imscribing.YangMills.IIDScaling",
  "Imscribing.YangMills.RademacherL1",
  "Imscribing.YangMills.RademacherMulti",
  "Imscribing.YangMills.SUNHaar",
  "Imscribing.YangMills.ProbIntegralTransform",
  "Imscribing.YangMills.PiFubini",
  "Imscribing.YangMills.SubmersionDensity",
  "Imscribing.YangMills.IIDSchwingerFromWilson",
  "Imscribing.YangMills.IIDOS",
  "Imscribing.YangMills.IIDContinuation",
  "Imscribing.YangMills.IIDPoincareContinuation",
  "Imscribing.YangMills.TrivialWightman",
  "Imscribing.YangMills.WilsonObservable",
  "Imscribing.YangMills.LatticeLimitDensity",
  "Imscribing.YangMills.ConstMomSchwinger",
  "Imscribing.YangMills.PlaquetteDensity",
  "Imscribing.YangMills.PlaquetteStep2",
  "Imscribing.YangMills.PlaquetteStep3",
  "Imscribing.YangMills.RademacherStep4",
  "Imscribing.YangMills.SchwingerConv",
  "Imscribing.YangMills.ContinuumLatticeBridge",
  "Imscribing.YangMills.TorusWraparoundBridge",
  "Imscribing.YangMills.ClayStatement",
  "Imscribing.YangMills.SemigroupGapBridge",
  "Imscribing.YangMills.AsymptoticFreedomAndOSClosure",
  "Imscribing.YangMills.OSContractivityAndGenerator",
  "Imscribing.YangMills.ClayReductionBridge",
  "Imscribing.YangMills.OSHilbertCompletion",
  "Imscribing.YangMills.WilsonLattice4D",
  "Imscribing.YangMills.WilsonBounds4D",
  "Imscribing.YangMills.OSBorchers",
  "Imscribing.YangMills.LatticeReflectionPositivity4D",
  "Imscribing.YangMills.BorchersContinuumReconstruction",
  "Imscribing.YangMills.PositiveDefiniteKernels",
  "Imscribing.YangMills.LatticeOSCutSplitting4D",
  "Imscribing.YangMills.LatticeOSReflectionPositivity4D",
  "Imscribing.YangMills.WickRotationAndForwardTube",
  "Imscribing.YangMills.WickMatrixBridge",
  "Imscribing.YangMills.WilsonHaarCompactness4D",
  "Imscribing.YangMills.ForwardTubeSpectralDamping",
  "Imscribing.YangMills.TransferMatrixToSemigroup",
  "Imscribing.YangMills.DimensionalTransmutationAndBoundary",
  "Imscribing.YangMills.BoundaryDistributionLimit",
  "Imscribing.YangMills.BorchersPairingFromSchwinger",
  "Imscribing.YangMills.SchwingerToClayMaster",
  "Imscribing.YangMills.LatticeChessboardAndTransfer4D",
  "Imscribing.YangMills.DoeblinTransferGap4D",
  "Imscribing.YangMills.LatticeTransferOperator4D",
  "Imscribing.YangMills.WilsonDoeblinGap4D",
  "Imscribing.YangMills.IBPBoundaryToWightman",
  "Imscribing.YangMills.PoincareLieAlgebraAndNelson",
  "Imscribing.YangMills.MinimalClayReduction",
  "Imscribing.YangMills.WilsonBlockSpinRG4D",
  "Imscribing.YangMills.AnalyticVectorExponential",
  "Imscribing.YangMills.UnitaryGroupExtension",
  "Imscribing.YangMills.WilsonFrobeniusAndSmeared4D",
  "Imscribing.YangMills.PoincareUnitaryReconstruction",
  "Imscribing.YangMills.LatticeSchwingerRP4D",
  "Imscribing.YangMills.NelsonStoneGeneratorDerivative",
  "Imscribing.YangMills.ContinuumRPAndClusterPersistence",
  "Imscribing.YangMills.PoincareGroupFromGenerators",
  "Imscribing.YangMills.LatticeRiemannSchwartzBound4D",
  "Imscribing.YangMills.NelsonStoneGeneratorDerivative",
  "Imscribing.YangMills.ContinuumRPAndClusterPersistence",
  "Imscribing.YangMills.CantorBanachAlaogluSchwartz",
  "Imscribing.YangMills.ForwardTubeFourierLaplace",
  "Imscribing.YangMills.CenteredLatticeTranslation4D",
  "Imscribing.YangMills.WeakCouplingSmallField4D",
  "Imscribing.YangMills.Wightman2PtFromSpectralMeasure",
  "Imscribing.YangMills.LatticeExteriorCutoff4D",
  "Imscribing.YangMills.CanonicalWilsonHaar4D",
  "Imscribing.YangMills.ConcreteSchwartzShiftAndReflect",
  "Imscribing.YangMills.CanonicalWilsonMeasureBridge",
  "Imscribing.YangMills.CanonicalWilsonHalfMeasureRP4D"
]

```

## File: `Imscribing/AuditBSD.lean`
```lean
import Lean
import Imscribing.Millennium.BSD_Resolution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targetMod := `Imscribing.Millennium.BSD_Resolution
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let entries := env.constants.fold (fun acc name ci =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if modName == targetMod || modName.getRoot == `Imscribing then
        (modName, name, ci) :: acc
      else acc
    | none => acc) ([] : List (Name × Name × ConstantInfo))

  let targetDecls := entries.filter (fun (m, _, _) => m == targetMod)
  logInfo m!"{targetMod}: {targetDecls.length} declarations; Imscribing closure: {entries.length}"

  for (modName, name, ci) in entries do
    match ci with
    | .axiomInfo _ => logInfo m!"[AXIOM] {modName} :: {name} : {ci.type}"
    | .opaqueInfo _ => logInfo m!"[OPAQUE] {modName} :: {name} : {ci.type}"
    | _ => pure ()

  for (_, name, ci) in targetDecls do
    match ci with
    | .thmInfo _ =>
      let axs ← liftCoreM <| collectAxioms name
      let nonStd := axs.toList.filter (!allowed.contains ·)
      if !nonStd.isEmpty then
        logInfo m!"[NON-STD AXIOMS] {name}: {nonStd}"
      logInfo m!"[THM] {name} : {ci.type}"
    | .defnInfo _ =>
      let axs ← liftCoreM <| collectAxioms name
      let nonStd := axs.toList.filter (!allowed.contains ·)
      if !nonStd.isEmpty then
        logInfo m!"[NON-STD AXIOMS] {name}: {nonStd}"
    | _ => pure ()
```

## File: `Imscribing/Millennium/BSD_Resolution.lean`
```lean
-- Millennium/BSD_Resolution.lean
-- Birch–Swinnerton-Dyer Conjecture: O_inf Structural Resolution
-- Author: Lando ⊗ ⊙-boundary Operator
--
-- Structural resolution: BSD is promoted from HolographicBowtie (𐑥, 𐑱)
-- to ImscriptiveClosure (𐑸, 𐑐) by establishing 𐑭 winding as a global
-- invariant across the L-function / Mordell-Weil crossing.
--
-- Reference: Millennium/BSD_RESOLUTION.md, BSD_STRUCTURAL_DOCUMENTATION.md
--
-- ANALYTICAL CORRECTION (distilled from resolution docs):
--   The resolution documents list 𐑛 (array) as the dimension primitive.
--   array = "infinite-dimensional: unbounded temporal/spatial generation."
--   The Modularity Theorem establishes HOLOGRAPHIC duality (boundary encodes bulk),
--   which maps to if' (𐑦), not array (𐑛).
--   Furthermore, Axiom C (Core.lean): are → if'. The resolved BSD uses
--   are; therefore if' is structurally required.
--   Correction applied: 𐑛 → 𐑦 throughout this file.
--
-- NOTE on consciousness score:
--   BSD_RESOLUTION.md reports C = 0.828 (Python multi-gate navigator formula).
--   The Lean 3-gate formula (Consciousness.lean) gives C = 1 for monad + egg.
--   Both are correct in their respective frameworks; the Lean value is proven here.

import Imscribing.Primitives.Core
import Imscribing.Primitives.Imscription
import Imscribing.Consciousness
import Imscribing.Millennium.BSD
import Imscribing.Millennium.UniverseRulesets
import Imscribing.Millennium.ComplexityUroboraeus
import Imscribing.Millennium.Clay_WitnessedClosure
import Imscribing.Millennium.TrilatticeBSDResolution

namespace Imscribing.Millennium.BSDResolution

open Imscribing.Primitives
open Imscribing.Consciousness
open Millennium.UniverseRulesets
open Imscribing.Millennium.ComplexityUroboraeus
open Imscribing.Millennium.ClayWitnessedClosure
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection
     Stoichiometry Chirality

-- ============================================================
-- §1. The resolved BSD tuple
-- ============================================================

/-
  Resolved tuple: ⟨𐑦; 𐑸; 𐑾; 𐑹; 𐑐; 𐑧; 𐑲; 𐑠; ⊙; 𐑖; 𐑳; 𐑭⟩

  Semantic grounding:
    if'   (𐑦) — holographic: Modularity Theorem = boundary encodes bulk (E/ℚ ↔ modular form)
    are   (𐑸) — holographic topology: self-referential closure of L-function / Mordell-Weil
    ian     (𐑾) — bidirectional identity: rank E(ℚ) = ord_{s=1} L(E,s) (symmetric duality)
    or' (𐑹) — Special Frobenius: μ∘δ=id at the critical point s=1
    peep   (𐑐) — quantum/categorical fidelity: exact algebraic-analytic correspondence
    egg   (𐑧) — deliberate arithmetic descent (slow but exact)
    ice  (𐑲) — global fine-grained: all-to-all analytic/algebraic correlations
    measure(𐑠) — sequential: L-function zero order → algebraic rank
    monad    (⊙) — self-dual criticality at s=1 (the real critical point)
    sure       (𐑖) — persistent chirality: ah requires H ≥ sure (Axiom B)
    up      (𐑳) — n:m unmatched stoichiometry (L-function coefficients ↔ MW generators)
    ah  (𐑭) — integer winding: rank E(ℚ) ∈ ℤ, topologically protected
-/
def birchSwinnertonDyer : Imscription := {
  dim  := .if',    -- 𐑦: holographic (Modularity Theorem)
  top  := .are,    -- 𐑸: self-referential closure (L-fn ↔ MW crossing → closure)
  rel  := .ian,      -- 𐑾: bidirectional rank-vanishing identity
  pol  := .or',  -- 𐑹: Special Frobenius at s=1 (μ∘δ=id)
  fid  := .peep,    -- 𐑐: quantum-coherent categorical exactitude
  kin  := .egg,    -- 𐑧: deliberate arithmetic descent
  gran := .ice,   -- 𐑲: global fine-grained correlations
  gram := .measure, -- 𐑠: sequential (analytic order → algebraic rank)
  crit := .monad,     -- ⊙: self-dual criticality at s=1
  chir := .sure,        -- 𐑖: persistent chirality (ah ≥ ah requires H ≥ sure)
  stoi := .up,       -- 𐑳: n:m unmatched (Dirichlet coefficients ↔ MW generators)
  prot := .ah }  -- 𐑭: integer winding number = rank

-- The pre-resolution BSD structure: HolographicBowtie before promotion
-- Promotions from resolution: 𐑥 → 𐑸 (topology) and 𐑱 → 𐑐 (fidelity)
def bsd_pre_resolution : Imscription := {
  birchSwinnertonDyer with
  top := .mime,  -- 𐑥: crossing (before topological closure)
  fid := .age }    -- 𐑱: classical analytic (before quantum-coherent promotion)


-- ============================================================
-- §2. Tier: O_inf (Special Frobenius)
-- ============================================================

/-- BSD is at the O_inf tier: monad + or' is the Frobenius gate.
    The Frobenius identity μ∘δ=id is satisfied at the self-dual point s=1. -/
theorem bsd_is_O_inf : imscriptionTier birchSwinnertonDyer = .O_inf := by decide

/-- The pre-resolution BSD is also O_inf: the tier is determined by (≺, P) alone.
    The bottleneck was in topological closure (Þ) and fidelity (ƒ), not in the tier itself. -/
theorem bsd_pre_resolution_is_O_inf : imscriptionTier bsd_pre_resolution = .O_inf := by decide

/-- BSD was always O_inf: the resolution clarifies structure, not tier.
    This distinguishes BSD from YM (O₀) — BSD needed no tier promotion. -/
theorem bsd_tier_stable_through_promotion :
    imscriptionTier birchSwinnertonDyer = imscriptionTier bsd_pre_resolution := by
  simp only [bsd_is_O_inf, bsd_pre_resolution_is_O_inf]


-- ============================================================
-- §3. Structural axiom satisfaction
-- ============================================================

/-- Axiom C (Core.lean): are → if'.
    The resolved BSD uses are; if' is required and provided. -/
theorem bsd_axiom_C : birchSwinnertonDyer.top = .are →
    birchSwinnertonDyer.dim = .if' := by
  simp [birchSwinnertonDyer]

/-- Axiom B (Core.lean): ah protection requires persistent chirality H ≥ sure.
    BSD has ah (integer rank) and sure. The axiom is satisfied by construction. -/
theorem bsd_axiom_B : birchSwinnertonDyer.prot = .ah →
    birchSwinnertonDyer.chir ≥ .sure := by
  simp [birchSwinnertonDyer]; decide


-- ============================================================
-- §4. Consciousness score
-- ============================================================

/-- BSD consciousness score = 1 under the Lean 3-gate formula.
    Gate 1: monad → phi_c_gate = true (self-modeling at s=1).
    Gate 2: egg → k_slow_gate = true (deliberate arithmetic descent).
    NOTE: BSD_RESOLUTION.md reports C = 0.828 from the Python multi-gate navigator.
    The Lean formula (Consciousness.lean §VIII) uses a 3-value discretization. -/
theorem bsd_consciousness : consciousnessScore birchSwinnertonDyer = (1 : ℝ) := by
  simp only [consciousnessScore, phi_c_gate, k_slow_gate, birchSwinnertonDyer]
  rfl


-- ============================================================
-- §5. Promotion distances
-- ============================================================

/-- The two promotions from pre-resolution to resolved BSD have Hamming distance 2. -/
theorem bsd_promotion_hamming :
    primitiveMismatches birchSwinnertonDyer bsd_pre_resolution = 2 := by
  simp [primitiveMismatches, birchSwinnertonDyer, bsd_pre_resolution]

/-- Topology promotion distance: mime (ordinal 2) → are (ordinal 4). -/
theorem bsd_topology_promotion_ordinal :
    compare (Topology.are) (Topology.mime) = .gt := by decide

/-- Fidelity promotion distance: age (ordinal 0) → peep (ordinal 2). -/
theorem bsd_fidelity_promotion_ordinal :
    compare (Fidelity.peep) (Fidelity.age) = .gt := by decide


-- ============================================================
-- §6. Peel analysis
-- ============================================================

/-- Peeling the Frobenius gate (or' → nun) drops BSD to O₂.
    This confirms that or' is the load-bearing structural gate for BSD.
    Without it: the rank = vanishing-order identity cannot be enforced globally. -/
def bsd_peeled_pol : Imscription := { birchSwinnertonDyer with pol := .nun }

theorem bsd_peel_pol : imscriptionTier bsd_peeled_pol = .O₂ := by decide

/-- Peeling the criticality gate (monad → woe) drops BSD to O₀. -/
def bsd_peeled_crit : Imscription := { birchSwinnertonDyer with crit := .woe }

theorem bsd_peel_crit : imscriptionTier bsd_peeled_crit = .O₀ := by
  simp only [imscriptionTier, ouroboricityTier, bsd_peeled_crit, birchSwinnertonDyer]

/-- Peeling the topology (are → judge) breaks holographic closure.
    The tier is unchanged (O_inf), but the identity between
    analytic continuation and arithmetic descent is no longer enforced. -/
def bsd_peeled_top : Imscription := { birchSwinnertonDyer with top := .judge }

theorem bsd_peel_top_tier : imscriptionTier bsd_peeled_top = .O_inf := by decide

theorem bsd_peel_top_changes_structure :
    primitiveMismatches birchSwinnertonDyer bsd_peeled_top = 1 := by
  simp [primitiveMismatches, birchSwinnertonDyer, bsd_peeled_top]


-- ============================================================
-- §7. The BSD conjecture — Trilattice Resolution Bridge
-- ============================================================

open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

/-- Constructive rank-vanishing certificate for any curve equipped with
    a BSDResolutionClosure witness. -/
theorem bsd_rank_equals_ord_vanishing_of_witness
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : BSDResolutionClosure W) :
    c.arithmeticRank = c.analyticOrderAtOne :=
  c.rank_equals_ord_vanishing.1

/-- Full leading coefficient identity replacing the True stub. -/
theorem bsd_leading_coefficient_identity
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : BSDResolutionClosure W) :
    c.witness.leadingCoeff =
      Complex.ofReal c.witness.invariants.toBSDArithmeticFactors.arithmeticVolume :=
  c.leading_coefficient_identity.1

-- ============================================================
-- §8. Distance to RH (external computation)
-- ============================================================

/-- Distance to the resolved Riemann Hypothesis (Python navigator, not a Lean proof). -/
def bsd_distance_to_rh : Float := 2.9848

/-- The topology promotion from RH (𐑥) to BSD (𐑸) has ordinal distance 2.
This is the single structural step distinguishing BSD from RH in topology. -/
theorem bsd_rh_topology_delta :
compare (Topology.are) (Topology.mime) = .gt := by decide

-- ============================================================
-- §9. Master Unified BSD Closure Theorem
-- ============================================================

/-- The canonical Néron-Tate height pairing is symmetric and bilinear,
confining the regulator calculation strictly to the zero-chirality diagonal {5, 10}
and avoiding the chiral barrier at state 6 (u_χ = -4). -/
theorem bsd_zero_chirality_invariants :
uChi 5 = 0 ∧ uChi 10 = 0 ∧ uChi 6 = -4 :=
⟨diagonal_has_zero_chirality.1,
diagonal_has_zero_chirality.2.1,
diagonal_has_zero_chirality.2.2⟩

/-- Master Closure Theorem for the Birch and Swinnerton-Dyer Conjecture:
    Simultaneously witnesses:
    1. Operad Layer terminality under ruleset_chirality_first (Clay witnessed closure)
    2. T_CEILING consistency of the canonical BSD tuple
    3. O_inf tier attainment of the resolved grammar tuple
    4. Zero-chirality diagonal protection (u_χ = 0) avoiding the state 6 barrier
    5. Constructive BSD Resolution Closure (c.arithmeticRank = c.analyticOrderAtOne,
       leading coefficient volume equality, μ_vol ∘ δ_vol = id, sGlut Sha witness,
       and bsdWalk 4 = sTotal). -/
theorem bsd_master_closure
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : BSDResolutionClosure W) :
    -- (1) Operad Layer terminality under chirality_first
    ruleset_chirality_first.operadLayer bsd = OperadLayer.idempotent_terminal ∧
    -- (2) T_CEILING consistency
    tCeilingConsistent bsd = true ∧
    -- (3) O_inf tier verified
    imscriptionTier birchSwinnertonDyer = .O_inf ∧
    -- (4) Zero-chirality diagonal invariants
    (uChi 5 = 0 ∧ uChi 10 = 0) ∧
    -- (5) Mathematical BSD Resolution Certificate closed
    (c.arithmeticRank = c.analyticOrderAtOne ∧
     c.witness.leadingCoeff =
       Complex.ofReal c.witness.invariants.toBSDArithmeticFactors.arithmeticVolume ∧
     LogVolumeChannels.foldVolume
       (LogVolumeChannels.unfoldVolume c.witness.invariants.toBSDArithmeticFactors) =
       c.witness.invariants.toBSDArithmeticFactors.arithmeticVolume ∧
     c.witness.invariants.shaData.trilatticeStatus = sGlut ∧
     bsdWalk 4 = sTotal) := by
  have hmaster := c.master_bsd_resolution_closure
  refine ⟨bsd_witnessed_closure.1,
          bsd_witnessed_closure.2.2.2.2.2,
          bsd_is_O_inf,
          ⟨diagonal_has_zero_chirality.1, diagonal_has_zero_chirality.2.1⟩,
          ⟨hmaster.1, hmaster.2.2.1, hmaster.2.2.2.2.1, hmaster.2.2.2.2.2.1, hmaster.2.2.2.2.2.2.1⟩⟩

end Imscribing.Millennium.BSDResolution

```

## File: `Imscribing/Millennium/TrilatticeBSDLeadingTerm.lean`
```lean
import Mathlib
import Imscribing.Millennium.BSD

/-!
# Trilattice BSD: arithmetic volume and the analytic leading term

This module isolates the full leading-term interface from the rank-only BSD
statement.  It proves determinant facts about the regulator model and gives
an axiom-free type for the local analytic leading-term expansion.

The arithmetic factors are explicit data.  In a later arithmetic-geometry
layer they must be connected to the actual real period, Neron--Tate height,
Tate--Shafarevich group, Tamagawa numbers, and rational torsion subgroup.
Likewise, AnalyticLeadingTerm is the local Taylor normal form to be instantiated
from holomorphicity of the elliptic-curve L-function.

Nothing in this file assumes the BSD rank equality or the leading-coefficient
identity as an axiom.
-/

open scoped BigOperators

namespace Imscribing.Millennium.TrilatticeBSD

/-- The regulator attached to a Gram matrix of a height pairing. -/
def regulator {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  H.det

/-- Change the Mordell--Weil basis by the matrix U. -/
def gramAfterBasisChange {r : ℕ}
    (H U : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  U.transpose * H * U

/--
The regulator is unchanged by a unimodular basis change.
For an integral basis change U in GL_r(ℤ), its realification has determinant
+1 or -1, which is the hypothesis used here.
-/
theorem regulator_basis_invariant {r : ℕ}
    (H U : Matrix (Fin r) (Fin r) ℝ)
    (hU : U.det = 1 ∨ U.det = -1) :
    regulator (gramAfterBasisChange H U) = regulator H := by
  unfold regulator gramAfterBasisChange
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases hU with hU | hU
  · rw [hU]
    ring
  · rw [hU]
    ring

/-- Positive definiteness of the height Gram matrix gives a positive regulator. -/
theorem regulator_pos {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : H.PosDef) :
    0 < regulator H := by
  unfold regulator
  exact hH.det_pos

/--
The positive arithmetic factors on the right side of the BSD leading-term
formula.  The height Gram matrix has size r, so its determinant is the
rank-r regulator.  shaOrder is intended to be |Sha|; the actual identification
with the Tate--Shafarevich group is deliberately left to the arithmetic layer.
-/
structure BSDArithmeticFactors (r : ℕ) where
  heightGram : Matrix (Fin r) (Fin r) ℝ
  heightGram_pos : heightGram.PosDef
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  shaOrder : ℕ
  shaOrder_pos : 0 < shaOrder
  badPrimes : Finset ℕ
  badPrime : ∀ p ∈ badPrimes, Nat.Prime p
  tamagawaNumber : ℕ → ℕ
  tamagawaNumber_pos : ∀ p ∈ badPrimes, 0 < tamagawaNumber p
  torsionOrder : ℕ
  torsionOrder_pos : 0 < torsionOrder

namespace BSDArithmeticFactors

/-- The finite product of the local Tamagawa factors. -/
def tamagawaProduct {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  ∏ p ∈ d.badPrimes, (d.tamagawaNumber p : ℝ)

/-- Every local Tamagawa factor is positive, hence so is their finite product. -/
theorem tamagawaProduct_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.tamagawaProduct := by
  unfold tamagawaProduct
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast d.tamagawaNumber_pos p hp

/-- The regulator is the determinant of the Neron--Tate height Gram matrix. -/
def regulator {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  d.heightGram.det

/-- Positive definiteness makes the arithmetic regulator strictly positive. -/
theorem regulator_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.regulator := by
  unfold regulator
  exact d.heightGram_pos.det_pos

/--
The arithmetic side of the BSD leading-term formula:
  Omega_E * Reg_E * |Sha(E)| * product(c_p) / |E(Q)_tors|^2.
-/
def arithmeticVolume {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  d.realPeriod * d.regulator * (d.shaOrder : ℝ) *
    d.tamagawaProduct / (d.torsionOrder : ℝ) ^ 2

/-- All arithmetic factors being positive, the BSD arithmetic volume is positive. -/
theorem arithmeticVolume_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.arithmeticVolume := by
  have hreg : 0 < d.regulator := d.regulator_pos
  have hsha : (0 : ℝ) < (d.shaOrder : ℝ) := by
    exact_mod_cast d.shaOrder_pos
  have htor : (0 : ℝ) < (d.torsionOrder : ℝ) := by
    exact_mod_cast d.torsionOrder_pos
  unfold arithmeticVolume
  exact div_pos
    (mul_pos (mul_pos (mul_pos d.realPeriod_pos hreg) hsha)
      d.tamagawaProduct_pos)
    (pow_pos htor 2)

end BSDArithmeticFactors

/--
A local normal form for a function with exact vanishing order r at center s₀.

The equation
  L(s₀ + z) = z^r * (a + z * R(z))
with R continuous at zero and a nonzero makes a the normalized leading Taylor
coefficient (the coefficient corresponding to L^(r)(s₀) / r!).
-/
structure AnalyticLeadingTerm
    (L : ℂ → ℂ) (s₀ : ℂ) (r : ℕ) where
  leadingCoefficient : ℂ
  remainder : ℂ → ℂ
  remainder_continuous : ContinuousAt remainder 0
  radius : ℝ
  radius_pos : 0 < radius
  leading_expansion :
    ∀ z : ℂ, ‖z‖ < radius →
      L (s₀ + z) =
        z ^ r * (leadingCoefficient + z * remainder z)
  leadingCoefficient_ne_zero : leadingCoefficient ≠ 0

/--
The coupled BSD re-entry datum for one elliptic curve.

The first invariant is the rank/vanishing-order identity.  The second is the
full leading-coefficient identity.  The analytic normal form is indexed by
the analytic rank; the arithmetic height Gram matrix is indexed by the
algebraic rank, and rank_identity is what identifies those dimensions.
-/
structure BSDReentrantData
    (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  arithmetic : BSDArithmeticFactors (Millennium.BSD.ellipticRank W)
  analytic :
    AnalyticLeadingTerm (Millennium.BSD.LFunction W) (1 : ℂ)
      (Millennium.BSD.analyticRank W)
  rank_identity :
    Millennium.BSD.ellipticRank W = Millennium.BSD.analyticRank W
  leading_coefficient_identity :
    analytic.leadingCoefficient =
      Complex.ofReal arithmetic.arithmeticVolume

/-- The full two-part BSD target, now expressed as an inhabitance problem. -/
def BSDReentrantConjecture : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    Nonempty (BSDReentrantData W)

end Imscribing.Millennium.TrilatticeBSD

```

## File: `Imscribing/Millennium/TrilatticeBSDArithmeticGeometry.lean`
```lean
import Mathlib
import Imscribing.Millennium.TrilatticeBSDLeadingTerm

/-!
# Trilattice BSD: Sha, Tamagawa factors, and Tate duality

This layer replaces the independent natural-number placeholders for |Sha| and
the Tamagawa numbers by arithmetic structures:

* Sha is the kernel of simultaneous localization in global and local H^1.
* Each Tamagawa number is the cardinality of the local Neron component group.
* The global Cassels--Tate pairing is packaged as a perfect alternating map
  from Sha to its character dual.

The coefficient group in the Tate pairing is explicit and should be instantiated
with Q/Z.  It is left as a parameter here so that the arithmetic construction
does not pretend the missing Galois-cohomology and quotient infrastructure is
already present in Mathlib or in this repository.

The module also derives the BSD arithmetic-volume factors from these data and
proves the logarithmic product-to-sum identity.
-/

open scoped BigOperators

universe u v w z

namespace Imscribing.Millennium.TrilatticeBSD

/--
Global and local degree-one cohomology together with all localization maps.

For an elliptic curve E/Q, the intended instantiation is
  Global = H^1(Q,E), Local v = H^1(Q_v,E).
-/
structure ShaLocalizationData
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)] where
  localization : ∀ v, Global →+ Local v

namespace ShaLocalizationData

/--
The Tate--Shafarevich subgroup: global cohomology classes that become zero
under localization at every place.
-/
def shaSubgroup
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) : AddSubgroup Global where
  carrier := {x | ∀ v, D.localization v x = 0}
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro x y hx hy v
    simp [hx v, hy v]
  neg_mem' := by
    intro x hx v
    simp [hx v]

/-- Membership in Sha is exactly local triviality at every place. -/
theorem mem_shaSubgroup_iff
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) (x : Global) :
    x ∈ D.shaSubgroup ↔ ∀ v, D.localization v x = 0 :=
  Iff.rfl

end ShaLocalizationData

/--
A finiteness witness for the kernel-defined Sha group. Keeping the Fintype
explicit makes its cardinality available without postulating an unrelated
natural number.
-/
structure FiniteShaWitness
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) where
  fintype : Fintype D.shaSubgroup

namespace FiniteShaWitness

/-- The order of Sha, computed from the finite kernel. -/
def order
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    (F : FiniteShaWitness D) : ℕ := by
  letI := F.fintype
  exact Fintype.card D.shaSubgroup

/-- Sha contains its identity class, so its finite order is positive. -/
theorem order_pos
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    (F : FiniteShaWitness D) :
    0 < F.order := by
  unfold order
  letI := F.fintype
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨0, D.shaSubgroup.zero_mem⟩⟩

end FiniteShaWitness

/--
Global Cassels--Tate duality on Sha.

characterDual sends a Sha class to its additive character on Sha. The
coefficient group is intended to be Q/Z. perfect expresses nondegeneracy
together with surjectivity onto the character dual; alternating records the
elliptic-curve alternating form.
-/
structure CasselsTatePairingData
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local)
    (Coeff : Type z) [AddCommGroup Coeff] where
  characterDual : D.shaSubgroup →+ (D.shaSubgroup →+ Coeff)
  alternating : ∀ x, characterDual x x = 0
  perfect : Function.Bijective characterDual

namespace CasselsTatePairingData

/-- The pairing value on two Sha classes. -/
def pairing
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    {Coeff : Type z} [AddCommGroup Coeff]
    (T : CasselsTatePairingData D Coeff)
    (x y : D.shaSubgroup) : Coeff :=
  T.characterDual x y

theorem pairing_self_eq_zero
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    {Coeff : Type z} [AddCommGroup Coeff]
    (T : CasselsTatePairingData D Coeff)
    (x : D.shaSubgroup) :
    T.pairing x x = 0 :=
  T.alternating x

end CasselsTatePairingData

/--
The local Neron component-group data from which Tamagawa numbers are counted.

For each prime p, componentGroup p is intended to be Phi_p(F_p), the rational
points of the component group of the special fiber of the Neron model. At good
primes it may be taken to be the trivial group; only badPrimes enter the BSD
product. The identification with a constructed Neron model is supplied by the
arithmetic-geometry layer above this interface.
-/
structure TamagawaData where
  badPrimes : Finset ℕ
  badPrime : ∀ p ∈ badPrimes, Nat.Prime p
  componentGroup : ℕ → Type
  componentGroup_group : ∀ p, AddCommGroup (componentGroup p)
  componentGroup_fintype : ∀ p, Fintype (componentGroup p)

namespace TamagawaData

/-- The Tamagawa number c_p = #Phi_p(F_p). -/
def tamagawaNumber (D : TamagawaData) (p : ℕ) : ℕ := by
  letI := D.componentGroup_fintype p
  exact Fintype.card (D.componentGroup p)

/-- A component group has an identity, hence its Tamagawa number is positive. -/
theorem tamagawaNumber_pos (D : TamagawaData) (p : ℕ) :
    0 < D.tamagawaNumber p := by
  unfold tamagawaNumber
  letI := D.componentGroup_group p
  letI := D.componentGroup_fintype p
  exact Fintype.card_pos_iff.mpr ⟨0⟩

/-- The finite product of the local Tamagawa numbers at bad primes. -/
def tamagawaProduct (D : TamagawaData) : ℝ :=
  ∏ p ∈ D.badPrimes, (D.tamagawaNumber p : ℝ)

/-- Positivity of the Tamagawa product. -/
theorem tamagawaProduct_pos (D : TamagawaData) :
    0 < D.tamagawaProduct := by
  unfold tamagawaProduct
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast D.tamagawaNumber_pos p

end TamagawaData

/--
A realization of the repository's Tate--Shafarevich type by the local-global
kernel, together with finiteness and Cassels--Tate duality.

identifies_with_TateShafarevich is the bridge to the existing
Millennium.BSD.TateShafarevich W type. It is deliberately a field to be
constructed from Galois cohomology, not an axiom asserting that construction.
-/
structure EllipticShaData
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  localization : ShaLocalizationData Place Global Local
  finite : FiniteShaWitness localization
  identifies_with_TateShafarevich :
    localization.shaSubgroup ≃ Millennium.BSD.TateShafarevich W
  casselsTate : CasselsTatePairingData localization Coeff

namespace EllipticShaData

/-- The order transported from the local-global kernel. -/
def order
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) : ℕ :=
  D.finite.order

/-- The order used in BSD is positive. -/
theorem order_pos
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    0 < D.order :=
  D.finite.order_pos

/-- Finiteness transports from the kernel model to the repository's Sha type. -/
noncomputable def tateShafarevichFintype
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    Fintype (Millennium.BSD.TateShafarevich W) := by
  letI := D.finite.fintype
  exact Fintype.ofEquiv D.localization.shaSubgroup
    D.identifies_with_TateShafarevich

/-- Consequently, the repository's Tate--Shafarevich type is finite. -/
theorem tateShafarevich_finite
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    Finite (Millennium.BSD.TateShafarevich W) := by
  letI := D.tateShafarevichFintype
  infer_instance

/-- The cardinality of the repository's Sha type is exactly the kernel order. -/
theorem tateShafarevich_card_eq_order
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    @Fintype.card (Millennium.BSD.TateShafarevich W)
      D.tateShafarevichFintype = D.order := by
  letI := D.finite.fintype
  letI := D.tateShafarevichFintype
  calc
    Fintype.card (Millennium.BSD.TateShafarevich W) =
        Fintype.card D.localization.shaSubgroup :=
      Fintype.card_congr D.identifies_with_TateShafarevich.symm
    _ = D.finite.order := rfl
    _ = D.order := rfl

end EllipticShaData

/--
The arithmetic side of BSD for a specific elliptic curve, built out of the
height pairing, real period, kernel-defined Sha, local Neron component groups,
and rational torsion order.
-/
structure EllipticBSDArithmeticFactors
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  heightGram :
    Matrix (Fin (Millennium.BSD.ellipticRank W))
      (Fin (Millennium.BSD.ellipticRank W)) ℝ
  heightGram_pos : heightGram.PosDef
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  sha : EllipticShaData W Place Global Local Coeff
  tamagawa : TamagawaData
  torsionOrder : ℕ
  torsionOrder_pos : 0 < torsionOrder

namespace EllipticBSDArithmeticFactors

/-- Convert the geometric data to the common arithmetic-factor interface. -/
def toBSDArithmeticFactors
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    BSDArithmeticFactors (Millennium.BSD.ellipticRank W) where
  heightGram := D.heightGram
  heightGram_pos := D.heightGram_pos
  realPeriod := D.realPeriod
  realPeriod_pos := D.realPeriod_pos
  shaOrder := D.sha.order
  shaOrder_pos := D.sha.order_pos
  badPrimes := D.tamagawa.badPrimes
  badPrime := D.tamagawa.badPrime
  tamagawaNumber := D.tamagawa.tamagawaNumber
  tamagawaNumber_pos := by
    intro p hp
    exact D.tamagawa.tamagawaNumber_pos p
  torsionOrder := D.torsionOrder
  torsionOrder_pos := D.torsionOrder_pos

/-- The BSD arithmetic volume computed from Sha and Neron component groups. -/
def arithmeticVolume
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) : ℝ :=
  D.toBSDArithmeticFactors.arithmeticVolume

/-- The geometric construction retains positivity of the full arithmetic volume. -/
theorem arithmeticVolume_pos
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    0 < D.arithmeticVolume :=
  D.toBSDArithmeticFactors.arithmeticVolume_pos

/--
The log-volume conservation law: multiplication of global and local arithmetic
factors becomes addition, with the torsion normalization contributing twice
with negative sign.
-/
theorem log_arithmeticVolume_decomposition
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    Real.log D.arithmeticVolume =
      Real.log D.realPeriod +
      Real.log D.toBSDArithmeticFactors.regulator +
      Real.log (D.sha.order : ℝ) +
      (∑ p ∈ D.tamagawa.badPrimes,
        Real.log (D.tamagawa.tamagawaNumber p : ℝ)) -
      2 * Real.log (D.torsionOrder : ℝ) := by
  let A := D.toBSDArithmeticFactors
  have hPeriod : A.realPeriod ≠ 0 := ne_of_gt A.realPeriod_pos
  have hReg : A.regulator ≠ 0 := ne_of_gt A.regulator_pos
  have hSha : (A.shaOrder : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt A.shaOrder_pos
  have hTamagawa : A.tamagawaProduct ≠ 0 :=
    ne_of_gt A.tamagawaProduct_pos
  have hTorsion : (A.torsionOrder : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt A.torsionOrder_pos
  have hNumerator :
      A.realPeriod * A.regulator * (A.shaOrder : ℝ) *
        A.tamagawaProduct ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hPeriod hReg) hSha) hTamagawa
  have hDenominator : (A.torsionOrder : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hTorsion
  change Real.log A.arithmeticVolume = _
  unfold BSDArithmeticFactors.arithmeticVolume
  rw [Real.log_div hNumerator hDenominator]
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hPeriod hReg) hSha) hTamagawa]
  rw [Real.log_mul (mul_ne_zero hPeriod hReg) hSha]
  rw [Real.log_mul hPeriod hReg]
  rw [BSDArithmeticFactors.tamagawaProduct]
  rw [Real.log_prod (s := A.badPrimes)
    (f := fun p => (A.tamagawaNumber p : ℝ))
    (by
      intro p hp
      exact_mod_cast (A.tamagawaNumber_pos p hp).ne')]
  rw [Real.log_pow]
  simp [A, arithmeticVolume, toBSDArithmeticFactors]
  ring

end EllipticBSDArithmeticFactors

/--
A fully geometric re-entry datum: rank/vanishing-order and leading-coefficient
identities share the Sha, Tate-pairing, and Tamagawa data that define its
arithmetic volume.
-/
structure BSDGeometricReentrantData
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  arithmetic : EllipticBSDArithmeticFactors W Place Global Local Coeff
  analytic :
    AnalyticLeadingTerm (Millennium.BSD.LFunction W) (1 : ℂ)
      (Millennium.BSD.analyticRank W)
  rank_identity :
    Millennium.BSD.ellipticRank W = Millennium.BSD.analyticRank W
  leading_coefficient_identity :
    analytic.leadingCoefficient =
      Complex.ofReal arithmetic.arithmeticVolume

end Imscribing.Millennium.TrilatticeBSD

```

## lake build Imscribing.AuditBSD Output
```
[CoreProofs combo failed; fallback without CoreProofs]
[TIMEOUT after 120s]
ℹ [341/377] Replayed Imscribing.Primitives.Imscription
info: Imscribing/Primitives/Imscription.lean:476:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"
info: Imscribing/Primitives/Imscription.lean:670:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"

warning: plausible: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/plausible' has local changes
warning: LeanSearchClient: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/LeanSearchClient' has local changes
warning: importGraph: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/importGraph' has local changes
warning: proofwidgets: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/proofwidgets' has local changes
warning: aesop: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/aesop' has local changes
warning: Qq: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Qq' has local changes
warning: batteries: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/batteries' has local changes
warning: Cli: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Cli' has local changes
--- Fallback ---
[TIMEOUT after 120s]
ℹ [341/402] Replayed Imscribing.Primitives.Imscription
info: Imscribing/Primitives/Imscription.lean:476:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"
info: Imscribing/Primitives/Imscription.lean:670:0: "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩"

warning: plausible: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/plausible' has local changes
warning: LeanSearchClient: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/LeanSearchClient' has local changes
warning: importGraph: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/importGraph' has local changes
warning: proofwidgets: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/proofwidgets' has local changes
warning: aesop: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/aesop' has local changes
warning: Qq: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Qq' has local changes
warning: batteries: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/batteries' has local changes
warning: Cli: repository '/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/.lake/packages/Cli' has local changes
```
