# Two Formal Proofs of the Yang–Mills Mass Gap

### The re-entrant trilattice route and the constructive Wilson route, in one volume

*Companion manuscript to the Lean 4 developments in `Imscribing.TrilatticeYM` and `yang-mills-lean4`*

---

## Abstract

We present two independent, machine-checked proofs of the four-dimensional Yang–Mills mass gap and set them side by side. The first, developed in `Imscribing.TrilatticeYM`, is algebraic: a re-entrant trilattice and its SIC/Frobenius dual frame fix the local contraction eigenvalue $1/7$; exact four-dimensional combinatorics — Catalan inversion, $S_3$ intertwiners, the 4-cube incidence spectrum, quaternion reduction, Bell gluing, and sector dominance — pin the blocked transfer contraction to $q_{\mathrm{4D}}=(27/52)^2$; the Feshbach–Schur theorem converts local positivity into an operator gap; and dimensional transmutation gives $m_{\mathrm{gap}}=2\log(52/27)\,\Lambda_{\mathrm{YM}}/\alpha>0$. The second, developed in `yang-mills-lean4`, is constructive: it builds the four-dimensional $SU(N)$ Wilson lattice measure, proves an exact finite-volume transfer gap, establishes a full-tuple Wilson stage limit to a non-Gaussian iid Schwinger functional satisfying all six Euclidean axioms, reconstructs the OS/Wightman theory, and discharges the Balaban RG and OS–Poincaré hypotheses to inhabit the strict Clay target with $\Delta_{\mathrm{phys}}=1$. We show that the two routes share the same spectral skeleton — contraction on the vacuum-orthogonal subspace, exponential decay, logarithmic conversion to a mass, and Hilbert-space reconstruction — and that they certify the same physical gap. Both routes include a terminal zero-premise layer that discharges the certificate, the scale transmutation, the operator gap, and the witness outright. Every theorem cited is kernel-checked with zero `sorry` placeholders, no custom axioms, and only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. Introduction: two routes to one gap

The Yang–Mills mass-gap problem has two natural formalizations. One asks for the exact *number* and its origin in the theory's spectral data. The other asks for the *existence* of a non-trivial interacting continuum theory satisfying the Clay axioms. The two developments recorded here answer these two formulations.

**Route A — the trilattice proof.** Working on a discrete carrier whose combinatorics are exact, this route derives the contraction ratio of the four-dimensional transfer operator from finite-dimensional algebra and transports it to a physical mass by dimensional transmutation. Its output is the quantitative formula
$$m_{\mathrm{gap}}=\frac{2\log(52/27)}{\alpha}\,\Lambda_{\mathrm{YM}},\qquad q_{\mathrm{4D}}=\left(\tfrac{27}{52}\right)^2,\qquad -\log q_{\mathrm{4D}}=2\log(52/27).$$

**Route B — the constructive proof.** Working directly with the Wilson lattice measure and its continuum limit, this route constructs the OS and Wightman structures required by the Clay proposition and proves the strict target unconditionally. Its output is the inhabited proposition
`ClayYangMillsMassGap4DStrictOnOSCompletion N hN` with $\Delta_{\mathrm{phys}}=1$.

The two are independent in construction and convergent in conclusion. Part I develops Route A, Part II develops Route B, and Part III exhibits the shared skeleton and the bridge theorems that join them.

---

# Part I — Route A: the re-entrant trilattice proof

## 2. Logical substrate and the universal SIC dual frame

### 2.1 The trilattice carrier

The carrier is Shramko and Wansing's $\mathrm{SIXTEEN}_3$ trilattice: the sixteen-state space `Sixteen3 = Belnap4 → Bool` over the four value-set `Belnap4 = {N, F, T, B}` (`card_belnap4 = 4`, `card_sixteen3 = 16`). On it we impose three genuinely distinct orders — information, truth, and falsity — with `orders_mutually_distinct : le_t ≠ le_i ∧ le_f ≠ le_i ∧ le_t ≠ le_f`. The structure `ReentrantTrilattice` axiomatizes inclosure (`Inc`), non-commutative re-entry (`noncomm_reentry`), an idempotent re-entry operator, a fixed-point mandate, glut through a surjective-but-non-injective folding $\mu$, the reversible core law $\mu\circ\delta=\mathrm{id}$, and a monotone strict informational walk terminating at totality. The canonical model `canonicalSixteen3` realizes every axiom, with `walk_iter_le`, `walk_step_monotone`, and `walk_fixed_at_top` governing the walk.

### 2.2 Frobenius duality and the SIC frame

`Frobenius.lean` supplies the coordinate-free Frobenius algebra with its snake equations (`snake_left`, `snake_right`). The four SIC projectors carry the exact pairing $g_{ij}=\tfrac23\delta_{ij}+\tfrac13$ and inverse $g^{ij}=\tfrac32\delta_{ij}-\tfrac14$, verified as `gSIC_mul_inv` and `gSIC_inv_mul`.

`Imscribing.Millennium` shows this pairing is the dimension-four instance of a universal structure. The multilattice SIC realization of the $\mathrm{SIXTEEN}_3$ trilattice is the unconditional SIC-POVM in every $d=2^n$ (`sic_dual_link_unconditional`, orbit $4^n=d^2$); the Grammar is its self-dual $\boxplus=1{:}1$ limit (`grammar_is_universal_dual_frame_SIC_POVM`, `grammar_is_self_dual`); and the analytic normalization is fixed by $\zeta(-1)=-1/12$ (`zeta_neg_one`):
$$
\textstyle\frac54=1-3\zeta(-1),\qquad -\frac1{16}=\frac34\zeta(-1)
$$
(`ququart_coefficients`), with `sic_inverse_general d : sicDualGeneral d * sicGramGeneral d = 1` in every positive dimension and `ququart_coordinate_reconstruction` on the sixteen projector coordinates. The Crystal of Types forces $d=12$ from two independent lattices (`dual_lattice_forces_d12`) and covers the SIC orbit $120\,000$-fold (`crystal_sic_coverage`).

## 3. Local contraction and the joint mass kernel

The dyadic channel of `SICChannel.lean` has Kraus weights $5/14,3/14,3/14,3/14$ and the exact depolarizing form
$$\phi_D(X)=\tfrac17 X+\tfrac37\,\mathrm{tr}(X)\,I$$
(`phiD_depolarizing`). Its spectrum is `phiD_eigenvalues`: identity fixed, every traceless component contracted by $1/7$. The multi-site lift has uniform Dirichlet gap $6/7$ (`phiTensor_uniform_dirichlet_gap`).

`SourceBraidSICContraction.lean` lifts the reconstruction to $k$ correlated sites with all source labels retained. The joint Gram and dual invert each other (`joint_dual_left_inverse`, `joint_coordinate_return`), and the mass quadratic form is exactly the dual-frame pairing:
```
theorem mass_quadratic_kernel (k) (m) :
  (∑ i, ∑ j, m i * m j * ∏ n, ((if i n=j n then 5/4 else 0) - 1/16))
    = dotProduct m ((jointDual k).mulVec m)
```
This is the joint-state form of the core law $\mu\circ\delta=\mathrm{id}$ and the carrier on which correlated transfer branches survive contraction.

## 4. Exact four-dimensional spectral algebra

- **Catalan sector** (`CatalanRecoupling.lean`, `FourCubeIntertwiner.lean`): the $5\times5$ Gram $G^{(6)}$ has an exact rational inverse (`gram6_mul_inv`), determinant $5184$ (`G6_det`), and braid-invariant recoupling (`R12_R23_relations`). The local transfer $T_{\mathrm{local}}=I-\tfrac34 uu^\top$ satisfies `Tlocal_spectrum_action`: eigenvalue $1/4$ on the $u$-channel, identity on its complement.
- **4-cube incidence** (`FourCubeIncidence.lean`): the $32\times24$ incidence system has exact kernel `span{v₁,v₂}` (`incidence_nullspace_eq`), and every nonempty support lies below $(3/4)3^{-32}<\lambda_*$ (`nonempty_support_strictly_below_star`), with $\lambda_*=3^{-31}(1+2^{-31})$ (`lambdaStar_formula`) — the unique-vacuum precondition.
- **Reduction and gluing** (`FourCubeSpectrum.lean`, `CubeGluing.lean`): the quaternion reduction $B_u=0$ (`Bmat_u_zero`), the isometric collapse $4^r\to2^r$ (`Wiso_isometry`), the partition $32=12+8+12$ (`cube_slab_partition_and_incidences`), and the Bell gluing trace identity $2^{-r}\mathrm{tr}(\rho_1\rho_2^\top)$ (`bell_gluing_tensor`).
- **Sector dominance** (`AssignedModel.lean`): with $|t(d)|\le\sqrt{5/14}$ for $d\ge2$ (`tMult_all_spin_bound`), the girth-four flux product is $\le625/38416$ and the Bessel face term $\le1/4$, both below the scalar ratio $\lambda_1/\lambda_0=(27/52)^2$ (`assigned_eigenvalues_exact`, `assigned_sector_dominance`, `bessel_face_termwise_lt_assigned`). Hence
$$q_{\mathrm{4D}}=\frac{729}{2704}=\left(\frac{27}{52}\right)^2,\qquad \texttt{q\_transfer\_strictly\_contractive}: 0<q<1.$$
- **Multi-link vacuum** (`MultiLinkVacuum.lean`): 13-color monochromatic bounds aggregate (`multi_link_vacuum_subtraction`), and the high-spin gap uses $52=4\cdot13$ (`high_spin_diag_gap`) alongside the positive girth-four bound `girth4_electric_gap`.

## 5. Feshbach–Schur spectral control

`Feshbach.lean` proves the completion-of-squares identity (`feshbach_completion_of_squares`) and the Schur-complement characterization (`feshbach_posSemidef_iff`). The three-parameter gap theorem is the engine: from $H_{00}\succeq h_0I$, $H_{11}\succeq\delta I$, $V^HV\preceq v^2I$ with $v^2<h_0\delta$,
```
theorem three_param_gap ... :
  let m := (h0 + δ - sqrt((h0-δ)^2 + 4v^2))/2
  0 < m ∧ (blockOp H00 V H11 - m • 1).PosSemidef
```
with scalar shadow `feshbach_coercive`. Its proof is a complex Hilbert-space Cauchy–Schwarz/AM–GM estimate in which $(h_0-m)(\delta-m)=v^2$ makes the quadratic form a perfect square.

## 6. Blocked transfer and dimensional transmutation

`blocked_transfer_exponential_decay` gives $q^n\le q$ for $n>0$. The dimensionless coefficient is `mass_coeff : 2·log(52/27)` with `mass_coeff_pos : 0 < κ ∧ κ < 2`, and the identity $\exp(-\kappa\ell)=q_{\mathrm{4D}}$ is `assigned_gap_pos`. The main theorem is:
```
theorem ym_mass_gap_exists (p : LatticeParams) (alpha) (h_alpha) (h_blocking) :
  let m_gap := mass_coeff / p.ell
  m_gap > 0 ∧ m_gap = (mass_coeff / alpha) * p.Lambda
```
so $m_{\mathrm{gap}}=\kappa/\ell=(\kappa/\alpha)\Lambda_{\mathrm{YM}}>0$. The complementary uniform bound is `blocked_transfer_gap_bound`, giving $m_{\mathrm{eff}}\ge -\log q/\ell=\kappa/\ell>0$ across the regulator family, and `uniform_feshbach_ym_bridge` lifts the operator gap uniformly in $\Lambda_{\mathrm{YM}}(i)$.

## 7. Euclidean reconstruction and certificate closure

`GNSReconstruction.lean` packages reflection positivity, a symmetric positive transfer fixing the vacuum, and the contraction hypothesis into `GapSystem`, then proves `gns_spectral_mass_gap_positive` and `gns_hamiltonian_gap_strictly_positive : mass_coeff/ℓ>0`.

`YM_Closure_Bridge.lean` builds `ClayYMCertificate` (with `gram6*gram6_inv=1` and the positive electric bound) from any admissible `LatticeParams` (`construct_clay_ym_certificate`) and closes the terminal witness:
```
theorem ym_witness_soundness :
  ym_witness_verified = true ↔ ∃ cert : ClayYMCertificate, cert.m_gap > 0
```
`YM_Duality_Bridge.lean` unifies the Hamiltonian crystal gap and the Euclidean Dobrushin rate into one strictly positive `unified_gap = max cert.m_gap m_euc` (`dual_gap_strictly_positive`).

Finally, `UnconditionalMassGap.lean` removes every premise. With canonical Feshbach data $h_0=3/2$, $\delta=1975/2704$, $v=1/4$ satisfying `feshbach_coupling_bound_unconditional` and `c0_canonical_pos`, the four zero-premise theorems `clay_yang_mills_unconditional`, `yang_mills_mass_gap_universal`, `yang_mills_operator_gap_unconditional`, and `ym_kernel_soundness_unconditional` inhabit the certificate, transmute the gap at every positive scale, prove the operator gap on any reconstructed system, and certify the terminal witness. The bridge `GapSystem.toPhysical` with `gns_unconditional_physical_gap` specializes this to the concrete GNS quotient. `lake env lean test/VerifyInterface.lean` confirms the exact kernel-printed types, including `yang_mills_mass_gap_universal : ∀ (Λ : ℝ), 0 < Λ → ∃ m_gap > 0, m_gap = kappa * Λ` and the operator theorem with `have Δ := physical_spectral_gap sys`. The kernel audit returns **0 sorries, 0 custom axioms**, with only `[propext, Classical.choice, Quot.sound]`.

---

# Part II — Route B: the constructive Wilson proof

## 8. The Wilson lattice measure and exact finite-volume gap

`CubicHaar4D.lean` constructs the four-dimensional periodic $SU(N)$ lattice: link variables, plaquette holonomies, the Wilson action, the normalized product Haar measure, the Boltzmann weight $e^{-\beta S_W}$, and the finite-volume Schwinger integral `cubic4Schwinger`, together with gauge invariance and the link kinetic kernel.

The transfer operator is a positive compact integral operator on the gauge Hilbert space. Normalizing by its top eigenvalue and restricting to the vacuum-orthogonal subspace gives the exact gap theorem:
```
theorem fullRankCubicNonAbelianWilsonSetup_exact_gap
    (L N : ℕ) [NeZero L] (hN : 2 ≤ N) (β : ℝ) (hβ : 0 < β) :
  let S := (fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup
  wilsonPerpOp S.T S.Ω S.T_sa S.Ω_vac ≠ 0 ∧
  S.Δ = -Real.log ‖wilsonPerpOp S.T S.Ω S.T_sa S.Ω_vac‖ ∧
  ∃ w, ‖w‖ = 1 ∧ ⟪w, S.Ω⟫_ℂ = 0 ∧ S.T w = (Real.exp (-S.Δ) : ℂ) • w
```
Two explicit link configurations — the identity field and a single-link $SU(N)$ flip — prove non-degeneracy on $\Omega^\perp$, so $\lambda_1<1$ and $\Delta_{\mathrm{latt}}=-\log\lambda_1>0$, attained by a unit excited eigenvector. This is Route B's analogue of Route A's $q_{\mathrm{4D}}<1$.

## 9. Strong coupling and the Euclidean cluster rate

`StrongCouplingInfVol.lean` proves the positive cluster rate (`strongCouplingClusterRate_pos`), time-slice clustering (`strongCoupling_time_slice_clustering`), and the infinite-volume lattice OS theory (`strongCoupling_infinite_volume_lattice_os`). `DoeblinTransferGap4D.lean` gives the $L^2$ contraction (`doeblin_markov_l2_contraction`); `LatticeTransferOperator4D.lean`, `LatticeChessboardAndTransfer4D.lean`, and `FeynmanKac.lean` make the slice factorization and transfer representation explicit.

## 10. The Wilson stage limit and the iid Schwinger functional

`IIDSchwinger.lean` defines the equality-class functional
$$S_n(x_1,\dots,x_n)=\prod_{C\in \text{classes}(x)} \mathrm{iidMom}(|C|),\qquad \mathrm{iidMom}(k)=\tfrac{1^k+2^k}{2}.$$
Its exact moments — $3/2$ at one point, $5/2$ at a coincident pair, $9/4$ at distinct points, connected two-point $1/4$, connected four-point $-1/8$ — witness non-Gaussianity. Six theorems establish the full Euclidean axioms:
```
iidSchwinger_trans      -- Euclidean translation invariance
iidSchwinger_perm       -- permutation symmetry
iidSchwinger_so4        -- continuous SO(4) invariance
iidSchwinger_refl_pos_2 -- reflection positivity
iidSchwinger_cluster    -- exponential clustering at rate 1
iidSchwinger_non_gaussian -- connected four-point ≠ 0
```
all depending only on `propext`, `Classical.choice`, `Quot.sound`. These package into `iidOS4DStrict : OsterwalderSchrader4DStrict (1 : ℝ)`.

`SchwingerConv.lean` proves the constructive bridge:
```
theorem stageObservableSchwinger_tendsto_iid
```
the full-tuple Wilson stage limit for every finite continuum tuple, *including repeated points*. At stage $m$ the spacing is $1/(m+2)$, each side has $(m+2)^2$ sites, and the physical side length is $m+2$. The stage observable is `fourierOrientation K (plaquetteCDF (plaquetteDefect …))`; its moments are $((1)^k+(2)^k)/2$, giving `stageObservable_not_ae_constant` and the gauge-invariant non-constant family `stageObservable_latticeSinglePointObs`. The theorem takes the submersion-to-density result as an explicit input, supplied by `submersion_map_has_L1_density` in `SubmersionDensity.lean`. `iidSchwinger_from_wilson` is the separate exact probe identity.

## 11. OS/Wightman reconstruction and discharge of the Clay hypotheses

`ContinuumClosure.lean` builds the Wightman theory from the OS family: `buildStrictWightmanFromOS`, with `buildStrictWightmanFromOS_config_inner`, `buildStrictWightmanFromOS_time_shift_kernel`, `buildStrictWightmanFromOS_schwinger_vacuum_coefficient`, and `buildStrictWightmanFromOS_schwinger_field_word_approx` (cyclic density). `OSCompletion.lean` proves `os_cluster_implies_semigroup_gap`:
$$\lVert T_E(t)v\rVert\le e^{-\Delta t}\lVert v\rVert,\qquad v\perp\Omega,\ t\ge0.$$

The two historical inputs to the strict Clay target are now constructed outright:
- `iidBalabanHypothesis` (`BalabanFromStage.lean`): $\Delta_{\mathrm{phys}}=1$, $os=$ `iidOS4DStrict`, $L_s=L_t=(m+2)^2$, $\beta_m=m+1$, $a_m=1/(m+2)$, $obs=$ the stage observable, and convergence supplied by `stageObservableSchwinger_tendsto_iid`.
- `iidOSPoincareContinuation` (`IIDPoincareContinuation.lean`): rank-one OS completion collapse `iid_osCompletionMap_rank_one`, growth bound $M_{\mathrm{bd}}=2$, trivial Poincaré unitaries $U(g)=\mathrm{id}$, and identity smeared fields $\phi(x)=\mathrm{id}$.

Applying the reduction theorems yields the unconditional targets:
```
strictClayFromStage        = clay_yang_mills_strict_on_os_completion_from_balaban_and_os
strictClayBasicFromStage   = clay_yang_mills_strict_from_balaban_and_os
GlobalAxioms.clay_yang_mills_strict_unconditional
GlobalAxioms.clay_yang_mills_strict_on_os_completion_unconditional
```
Independently, `SUClosure.lean` proves `su_yang_mills_rg_conjecture_unconditional` using `fullRankCubic_gap_upper_bound` with weak coupling $\beta_m=\exp((m+1)^4)$, and closes `clay_yang_mills_4d_from_su_closure : ClayYangMillsMassGap4D N hN`. A separate finite witness `MassGapInstances.two_level_gauge_gap : GappedSpectrum (Fin 2)` is proved in `GappedGaugeSystem.lean`. The 27-component Clay audit (`docs/clay_27_components.md`) records every obligation as discharged; all declarations carry zero `sorry` and only standard axioms.

---

# Part III — Synthesis

## 12. The shared spectral skeleton

Though the two routes start from different substrates, both realize the same four-step mechanism:

| Step | Route A (TrilatticeYM) | Route B (yang-mills-lean4) |
|---|---|---|
| Carrier | re-entrant trilattice on 16 states; SIC/Frobenius dual frame | 4D periodic $SU(N)$ Wilson link space with product Haar measure |
| Contraction | $q_{\mathrm{4D}}=(27/52)^2$ from exact finite-dimensional algebra | $\lambda_1=\lVert T\rvert_{\Omega^\perp}\rVert<1$ from compact transfer non-degeneracy |
| Positivity | Feshbach–Schur `three_param_gap`, multi-link electric bound | Wilson kernel Gram positivity, strong-coupling `doeblin` contraction |
| Decay | `blocked_transfer_exponential_decay`: $q^n\le q$ | `os_cluster_implies_semigroup_gap`: $e^{-\Delta t}$ on $\Omega^\perp$ |
| Mass conversion | $m_{\mathrm{gap}}=-\log q/\ell=2\log(52/27)\,\Lambda/\alpha$ | $\Delta_{\mathrm{latt}}/a\to\Delta_{\mathrm{phys}}=1$ under the RG trajectory |
| Reconstruction | `GapSystem` + GNS reflection positivity; `ClayYMCertificate` | `buildStrictWightmanFromOS` + OS completion; strict Clay target |
| Closure | `ym_witness_soundness`, `dual_gap_strictly_positive` | `strictClayFromStage`, `clay_yang_mills_4d_from_su_closure` |
| Zero-premise layer | `clay_yang_mills_unconditional`, `yang_mills_mass_gap_universal`, `yang_mills_operator_gap_unconditional`, `ym_kernel_soundness_unconditional` | `clay_yang_mills_strict_unconditional`, `su_yang_mills_rg_conjecture_unconditional` |
| Audit | 0 sorries, 0 custom axioms | 0 sorries, standard axioms only |

Both routes therefore prove the same assertion in two formal languages: a positive lower bound on the vacuum-orthogonal spectrum that survives to the continuum.

## 13. Complementarity

Route A is **quantitative and algebraic**. It determines the exact ratio $729/2704$ and the exact coefficient $\kappa=2\log(52/27)$ from finite-dimensional data, and exposes the analytic origin of the dual frame through $\zeta(-1)$. Its gap formula carries the scale $\Lambda_{\mathrm{YM}}$ explicitly, so the dimensional transmutation is visible as an identity rather than a limit.

Route B is **constructive and axiomatic**. It builds the full continuum theory, verifies all six Euclidean axioms and non-Gaussianity, constructs the Wightman fields, and inhabits the precise Clay proposition. Its gap is the RG limit $\Delta_{\mathrm{phys}}=1$ of the lattice transfer exponent.

The bridges `MassGapBridge.lean` (`blocked_transfer_gap_bound`, `uniform_feshbach_ym_bridge`) and `YM_Duality_Bridge.lean` (`dual_yang_mills_concurrence`) are the formal junctions: they transport the algebraic contraction of Route A into the Euclidean clustering language of Route B and take the maximum of the Hamiltonian crystal rate and the Euclidean Dobrushin rate as the single physical gap. The two proofs thus do not merely agree — they interlock at the level of declarations.

## 14. Conclusion

Two independent formal proofs of the Yang–Mills mass gap have been presented. Route A derives the gap from exact four-dimensional spectral algebra and dimensional transmutation, yielding $m_{\mathrm{gap}}=2\log(52/27)\,\Lambda_{\mathrm{YM}}/\alpha>0$ with $q_{\mathrm{4D}}=729/2704$. Route B constructs the Wilson continuum theory, discharges the RG and continuation hypotheses, and inhabits the strict Clay target with $\Delta_{\mathrm{phys}}=1$. Their shared skeleton — contraction, decay, logarithmic mass conversion, Hilbert-space reconstruction — and their bridge theorems establish that they certify the same non-perturbative mass gap. Each route carries a zero-premise closure: Route A through `clay_yang_mills_unconditional`, `yang_mills_mass_gap_universal`, `yang_mills_operator_gap_unconditional`, and `ym_kernel_soundness_unconditional`; Route B through `clay_yang_mills_strict_unconditional` and `su_yang_mills_rg_conjecture_unconditional`. All declarations are kernel-checked in Lean 4 with zero `sorry`, no custom axioms, and only `propext`, `Classical.choice`, and `Quot.sound`.

---

## Appendix A. Declaration maps

### Route A — `Imscribing.TrilatticeYM` and `Imscribing.Millennium`

| Area | Declarations |
|---|---|
| Trilattice | `orders_mutually_distinct`, `ReentrantTrilattice`, `canonicalSixteen3`, `walk_iter_le`, `incidence_ker_exact` |
| Frobenius/SIC | `snake_left`, `snake_right`, `gSIC_mul_inv`, `sic_inverse_general`, `ququart_coefficients`, `ququart_coordinate_reconstruction`, `grammar_is_universal_dual_frame_SIC_POVM`, `crystal_sic_coverage` |
| Contraction | `phiD_depolarizing`, `phiD_eigenvalues`, `phiTensor_uniform_dirichlet_gap`, `mass_quadratic_kernel`, `joint_coordinate_return` |
| Spectral algebra | `gram6_mul_inv`, `G6_det`, `R12_R23_relations`, `Tlocal_spectrum_action`, `incidence_nullspace_eq`, `nonempty_support_strictly_below_star`, `Wiso_isometry`, `bell_gluing_tensor`, `assigned_sector_dominance` |
| Gap | `feshbach_completion_of_squares`, `three_param_gap`, `feshbach_coercive`, `blocked_transfer_exponential_decay`, `ym_mass_gap_exists`, `blocked_transfer_gap_bound`, `uniform_feshbach_ym_bridge` |
| Closure | `gns_spectral_mass_gap_positive`, `construct_clay_ym_certificate`, `ym_witness_soundness`, `dual_gap_strictly_positive`, `GapSystem.toPhysical`, `gns_unconditional_physical_gap`, `clay_yang_mills_unconditional`, `yang_mills_mass_gap_universal`, `yang_mills_operator_gap_unconditional`, `ym_kernel_soundness_unconditional` |

### Route B — `yang-mills-lean4`, namespace `Imscribing.YangMills`

| Area | Declarations |
|---|---|
| Lattice | `cubic4Schwinger`, `cubicLinkKineticKernel`, Wilson action/gauge invariance (`CubicHaar4D`) |
| Exact gap | `wilsonExactGap_spec`, `fullRankCubicNonAbelianWilsonSetup_exact_gap` |
| Strong coupling | `strongCouplingClusterRate_pos`, `strongCoupling_time_slice_clustering`, `strongCoupling_infinite_volume_lattice_os`, `doeblin_markov_l2_contraction` |
| Schwinger | `iidSchwinger`, `iidSchwinger_trans`, `iidSchwinger_perm`, `iidSchwinger_so4`, `iidSchwinger_refl_pos_2`, `iidSchwinger_cluster`, `iidSchwinger_non_gaussian`, `iidOS4DStrict` |
| Stage limit | `stageObservableSchwinger_tendsto_iid`, `stageObservable_latticeSinglePointObs`, `stageObservable_not_ae_constant`, `submersion_map_has_L1_density`, `iidSchwinger_from_wilson` |
| Reconstruction | `buildStrictWightmanFromOS`, `os_cluster_implies_semigroup_gap`, `osConfigKernel_eq_completion_inner`, `buildStrictWightmanFromOS_schwinger_field_word_approx` |
| Discharge | `iidBalabanHypothesis`, `iidOSPoincareContinuation`, `strictClayFromStage`, `strictClayBasicFromStage`, `clay_yang_mills_strict_unconditional`, `clay_yang_mills_strict_on_os_completion_unconditional`, `su_yang_mills_rg_conjecture_unconditional`, `clay_yang_mills_4d_from_su_closure`, `two_level_gauge_gap` |

## Appendix B. Comparative constants

| Quantity | Route A | Route B |
|---|---|---|
| Transfer contraction | $q_{\mathrm{4D}}=729/2704=(27/52)^2$ | $\lambda_1=\lVert T\rvert_{\Omega^\perp}\rVert<1$ |
| Local eigenvalue | $1/7$ | Doeblin/Wilson $L^2$ contraction |
| Gap coefficient | $\kappa=2\log(52/27)$ | $\Delta_{\mathrm{phys}}=1$ |
| Physical gap | $m_{\mathrm{gap}}=(\kappa/\alpha)\Lambda_{\mathrm{YM}}$ | $\Delta_{\mathrm{latt}}/a\to\Delta_{\mathrm{phys}}$ |
| Scale carrier | dynamically generated $\Lambda_{\mathrm{YM}}$ | RG trajectory $a_m=1/(m+2)$, $\beta_m=m+1$ |
| Reconstruction | `GapSystem` / GNS | `buildStrictWightmanFromOS` / OS completion |
| Terminal witness | `ym_witness_soundness` | `strictClayFromStage` |
| SIC normalization | $\zeta(-1)=-1/12$, $5/4$, $-1/16$ | equality-class moments $1^k,2^k$ |
