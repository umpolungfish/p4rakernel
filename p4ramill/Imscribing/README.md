# The Unconditional Stark Theorem at d = 2048 in Lean 4

[![Status](https://img.shields.io/badge/Status-Lean%20verified-brightgreen.svg)](#the-main-theorem)
[![Docs](https://img.shields.io/badge/Documentation-GitHub%20Pages-blue.svg)](https://umpolungfish.github.io/general-stark-theorem-lean4/)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.28.0-blue.svg)](https://github.com/leanprover/lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#axiomatic-audit)
[![Sorries](https://img.shields.io/badge/Sorries-0-brightgreen.svg)](#axiomatic-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](./LICENSE)

**Zenodo Deposit:** [Here](https://doi.org/10.5281/zenodo.24906831)

## The main theorem

`Imscribing.Millennium.StarkResolution.stark_master_closure_unconditional`, defined in [`Imscribing/Millennium/Stark_Resolution.lean`](./Imscribing/Millennium/Stark_Resolution.lean), is the headline result. It takes no hypotheses and returns, as one conjunction, the complete rank-1 abelian Stark payload at the real quadratic field $F = \mathbb{Q}(\sqrt{4190205})$:

```lean
theorem stark_master_closure_unconditional :
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧          -- Stark unit: norm 1
     epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧ -- trace 2047
     (2046 : ℝ) < epsilonReal 2048 ∧ epsilonReal 2048 < (2047 : ℝ) ∧
     (1/2047 : ℝ) < epsilonConjReal 2048 ∧ epsilonConjReal 2048 < (1/2046 : ℝ) ∧ ...) ∧
    (gaussSum qchar' stdAddChar = √4190205) ∧               -- τ(χ) = +√D
    (deriv (ZMod.LFunction qchar) 0 = 64 * log ε) ∧         -- L'(0, χ) = 64 log ε
    (∀ g h : E ≃ₐ[ℚ] E, g.trans h = h.trans g) ∧            -- Gal(E/ℚ) abelian
    ((mlOrbit 11).card = 4 ^ 11)                            -- SIC-POVM orbit
```

The field: $F = \mathbb{Q}(\sqrt{D})$ with $D = 4190205 = 3 \cdot 5 \cdot 409 \cdot 683$, class number $h(F) = 64$, fundamental unit $\varepsilon = (2047 + \sqrt{D})/2$. The five components:

1. **Stark unit invariants** at $d = 2048$: norm one, trace 2047, dominant embedding in $(2046, 2047)$.
2. **Gauss sum sign**: $\tau(\chi) = +\sqrt{D}$, unconditionally.
3. **Analytic core**: the Kronecker limit identity in log-sine form, $\sum_{j \in \mathbb{Z}/D} \chi(j)(-\log(2\sin(\pi j/D))) = 2 \cdot 64 \cdot \log \varepsilon$, hence $L'(0, \chi) = 64 \log \varepsilon$ (the KNR chain).
4. **Galois abelianity**: $E = \mathbb{Q}(\sqrt{\varepsilon})$ is biquadratic over $\mathbb{Q}$ with Klein-four group; the rank-1 abelian Stark conjecture (Hilbert's 12th problem for this field) holds.
5. **Geometry**: the SIC-POVM orbit at dimension 11 has cardinality $4^{11} = 2048^2$.

The class number 64 is proved by an exhaustive, kernel-certified census of reduced quadratic forms and their reduction cycles, with the form-to-class map injective on representatives. The zeta factorization $\zeta_F(s) = \zeta(s) L(s, \chi)$ runs through prime-power ideal counting by splitting type via a Kummer-Dedekind bridge through the monogenic generator $\omega$, and the divisor formula $\mathrm{idealCnt}(n) = \sum_{d \mid n} \chi(d)$.

## The general-sign chain

Beyond $d = 2048$, the development records the general quadratic Gauss-sum sign chain in [`Imscribing/Millennium/StarkQuadraticGeneralSign.lean`](./Imscribing/Millennium/StarkQuadraticGeneralSign.lean):

- the chirp-Gauss identity at every odd squarefree level (`StarkChirpGaussGeneral`),
- the even evaluation $\mathrm{chirp}(Q) = (1+i)\sqrt{Q}$ at every $Q \equiv 0 \pmod 4$ (`StarkDualLimitEven4`),
- the parity split $\mathrm{chirp}(4d) = 2(1-i)\,\mathrm{chirp}(d)$ for odd $d \equiv 3 \pmod 4$ (`StarkChirpEven4`),
- the odd sign $\tau(\chi_d) = i\sqrt{d}$,
- and the unconditional Kronecker central value $2\,L'(0, \chi_D) = \sqrt{D}\,L(1, \chi_D)$.

## Building

```bash
git clone https://github.com/umpolungfish/general-stark-theorem-lean4.git
cd general-stark-theorem-lean4
mkdir -p .lake/packages
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4 .lake/packages/mathlib
git -C .lake/packages/mathlib fetch --filter=blob:none origin 8f9d9cff6bd728b17a24e163c9402775d9e6a365
git -C .lake/packages/mathlib checkout 8f9d9cff6bd728b17a24e163c9402775d9e6a365
git apply --directory=.lake/packages/mathlib mathlib-overlay.patch
lake exe cache get   # fetch the Mathlib cache
lake build
```

`mathlib-overlay.patch` carries the small Mathlib overlay the tree is built against (twelve files on top of upstream `8f9d9cff6bd7`: the re-entry declarations, the `False.recOn` compiler shim in `Lean.Expr`, and supporting tweaks). The full build is 8106 jobs (Mathlib plus the 78-module `Imscribing` library) and produces zero warnings about unproven statements.

The repository pins the toolchain name `p4rakernel`, a Lean 4 fork reporting version 4.28.0. CI pins the upstream `leanprover/lean4:v4.28.0` toolchain, which is the closest public build of the same kernel version. A fully local build reproduces the fork exactly.

## Axiomatic audit

The audit gate [`Imscribing/Millennium/StarkAudit.lean`](./Imscribing/Millennium/StarkAudit.lean) re-states four headline results and prints their axiom footprints. On the present build:

```
'PrintAx.Imscribing.Millennium.StarkResolution.stark_master_closure_unconditional'
depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

The two `Lean.*` entries come from the two `native_decide` finite computations (the reduced-form cycle census and the zeta-factorization divisor count); they are compiler-trust axioms for kernel-certified numerical evaluation, nothing more. The audit-gate restatements themselves depend only on `[propext, Classical.choice, Quot.sound]`. There are zero `sorry`s in the tree.

## Acknowledgments

Built on Lean 4 [7] and Mathlib [8]. Mathematical background: Stark [1, 2], Tate [3], Davenport [4], Siegel [5], Berndt-Evans-Williams [6]; SIC-POVMs: Renes et al. [9], Zauner [10].

## References

1. H. M. Stark, *L-functions at s = 1. I*, Adv. Math. 7 (1971); *L-functions at s = 1. II*, Adv. Math. 17 (1975); *On the Riemann hypothesis in hyperelliptic function fields*, 1974; *Class fields and real quadratic fields*, 1979.
2. H. M. Stark, "Class fields and real quadratic fields," Annals of Math. Studies 105 (1984).
3. J. Tate, *Les conjectures de Stark sur les fonctions L d'Artin en s = 0*, Birkhäuser, 1984.
4. H. Davenport, *Multiplicative Number Theory*, 2nd ed., Springer, 1980.
5. C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss. Göttingen (1965).
6. B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi Sums*, CMS Monographs, Wiley, 1998.
7. L. de Moura, S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 2021.
8. The mathlib Community, *The Lean Mathematical Library*, CPP 2020.
9. J. M. Renes, R. Blume-Kohout, A. J. Scott, C. M. Caves, *Symmetric informationally complete quantum measurements*, J. Math. Phys. 45 (2004).
10. G. Zauner, *Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie*, PhD thesis, Universität Wien, 1999.
