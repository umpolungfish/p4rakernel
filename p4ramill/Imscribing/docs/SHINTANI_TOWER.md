# Shintani Tower

Modules implementing the Shintani–Stark tower in `Imscribing/Millennium/`:

- `SIC2kOrbit.lean` — phase space `ZMod(2^k) × ZMod(2^k)`, symplectic form, Weyl–Heisenberg orbit `mlOrbit`, cardinality `4^k`.
- `StarkTower2k.lean` — Pell-unit tower over discriminants `δ(2^k)`; the blueprint quartic `X^4-(2^k-1)X^2+1` is **false** (countercheck `ε²+ε⁻² = 4190207 ≠ 2047` at `k=11`); corrected coefficient `((2^k-1)^2-2)` proved in `pellUnit_quartic`.
- `ShintaniBase.lean` — Layer 1 cone tiling (`existsUnique_shintani_translate`), Layer 2 parallelepiped representatives (`parallelepipedReps`, `mem_parallelepipedReps_iff`), ideal ℤ-basis extraction (`nonzeroIdealZBasis`, `exists_ideal_generators`).
- `ShintaniBarnesAnalytic.lean` — convergent-region Barnes double zeta: `barnesDoubleZeta` for real `s>2`, absolute summability by `C(1+m)^(-s/2)(1+n)^(-s/2)` comparison, single-term Mellin `∫₀^∞ t^(s-1)e^(-λt)=λ^(-s)Γ(s)`, summed Mellin formula `Gamma s * ζ₂(s;w,ω) = ∫ t^(s-1)e^(-wt)/((1-e^(-ω₁t))(1-e^(-ω₂t))) dt` (`gamma_mul_barnesDoubleZeta_eq_integral`).
- `ShintaniBarnesLayer3.lean` — Barnes double-zeta model (`PeriodPair`, `BarnesDoubleZetaModel`), double sine `S₂`, `ρ₂`-cancellation (`rho_cancel`), `shintani_L_deriv_zero_formula`.
- `ShintaniStarkUnit.lean` — Layer 4: partial unit products, character-weighted Stark unit, `exp_L_deriv_zero_eq_starkUnit`, Galois realization `ShintaniGaloisRealization`, `artin_map_starkCombination`, `extractIdealGenerators`.
- `StarkDirichletClassNumber.lean` — Dirichlet class number formula from `NumberField.dedekindZeta_residue_def` + factorization `ζ_F = ζ·L(χ_D)`; `classNumber_F_eq_64` **derived** from the regulator equation and `L'(0,χ) = 64·log ε`, not assumed.
- `ShintaniMasterClosure.lean` — `ShintaniMasterPayload`, 5-fold `shintani_master_closure`, `grand_shintani_stark_synthesis_d2048` (unconditional master ∧ `4^11` orbit ∧ Stark unit `= ε^64` ∧ Artin covariance).

All eight modules are reachable from the focus files (`ShintaniMasterClosure`, `StarkDirichletClassNumber`, `Stark_Resolution`); the analytic Mellin input is referenced as `shintani_barnes_mellin_convergent` in `ShintaniMasterClosure`, and the Pell unit as `package_eps_eq_pellUnit_eleven` in `StarkDirichletClassNumber`.

Open analytic inputs (named, not stubbed): analytic continuation of `ζ₂` to `s=0` (Hankel-contour / Hurwitz functional-equation step giving Bernoulli value `B_{2,2}` and Lerch derivative, hence a concrete `BarnesDoubleZetaModel` instance), the double-sine trig shift `S₂(w+ω₁) = 2 sin(πw/ω₂) S₂(w)`, and the unit-index computation identifying the abstract `eps` with `epsilonReal 2048` (the `package4190205` instance pins the period at `D = 4190205`). The convergent-region Mellin formula for `s>2` is now proved in `ShintaniBarnesAnalytic.lean`.

Blueprint defects corrected during implementation: spliced Dirichlet proof tail rewritten; missing Layer-3 middle reconstructed; duplicate `HalfOpenCone`/`unitAct` and `EmbeddedLatticeCoset` definitions deduplicated into `ShintaniBase.lean`; absent-in-Mathlib names (`kroneckerChar`, `QuadraticField`, `Nat.sqfreePart`, `Submodule.free_of_pid`) replaced with in-tree/Mathlib constructions.
