import Imscribing.Millennium.BSD_W11a1_Pinning
import Imscribing.Millennium.BSD_W11a1_EndoAlgebra

/-!
# W11a1 kernel counting: the Hasse bound for `t_p` from degree form positivity

The second uniform input of the pinning reduction, `h_t : t_p² ≤ 4p`, is
closed here from a single narrow geometric axiom, the kernel-counting
equality in the endomorphism order of the special fiber of `X₀(11) = E`:

* `W11a1_kernelCount`: for every prime `p ≠ 11` (good reduction) and every
  nonzero `α = mΦ + n` in `ℤ[Φ]`, the Rosati/Weil degree form satisfies
  `deg(α) = |ker α| ≥ 1`.

The algebra half is `W11a1_hasse_of_kernelCount` in `BSD_W11a1_EndoAlgebra`
(kernel counting ⟹ norm positivity ⟹ Hasse square bound, via
`W11a1_hasse_of_normForm`).  This module packages the axiom into the
`h_t` hypothesis shape consumed by `W11a1_eichler_shimura_of_congruence_and_hasse`
and states the correspondingly shrunk reduction
`W11a1_eichler_shimura_of_congruence_kernelCount`: the Eichler-Shimura
coefficient match now rests on exactly

1. the mod-`p` congruence `c11 p ≡ t_p` for odd `p ≠ 11` (entry a + b + c),
2. the Hasse bound for the form coefficients `|c11 p| ≤ 2√p` (entry d),
3. kernel counting in `ℤ[Φ]` (this module, closes `h_t`).

with the primes `2, 3, 5, 7, 13` decided in the tree and `11` the bad prime.
-/

namespace Imscribing.Millennium.TrilatticeBSD

/-- **Kernel-counting input (entry f, geometric half):** on the special fiber
of `X₀(11)` over `𝔽_p` (`p ≠ 11`, good reduction), every nonzero element
`α = mΦ + n` of the Frobenius order `ℤ[Φ]` has degree
`deg(α) = p m² + t_p mn + n² = |ker α| ≥ 1`.

This is the only point where the quadratic order meets an actual kernel
cardinality; it is what breaks the circularity `t_p² ≤ 4p ⟺ N positive
definite`. -/
axiom W11a1_kernelCount (p : ℕ) [Fact (Nat.Prime p)] (hp11 : p ≠ 11) :
    ∀ α : QuadElt, α ≠ (0, 0) →
      1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) p α

/-- The Hasse square bound for `t_p` from kernel counting, in the exact
hypothesis shape of the pinning reduction. -/
theorem W11a1_hasse_t_of_kernelCount (p : ℕ) [Fact (Nat.Prime p)] (hp11 : p ≠ 11) :
    ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) :=
  W11a1_hasse_of_kernelCount p (Nat.Prime.two_le (Fact.out (p := Nat.Prime p)))
    (W11a1_kernelCount p hp11)

/-- **Shrunk two-input reduction**: the mod-`p` Eichler-Shimura congruence
and the Hasse bound on the form coefficients alone, together with kernel
counting (which supplies `h_t`), give the full coefficient match. -/
theorem W11a1_eichler_shimura_of_congruence_kernelCount
    (h_cong : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      (c11 p : ZMod p) = (frobeniusTraceAtPrime W11a1_int p : ZMod p))
    (h_a : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      ((c11 p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ)) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n :=
  W11a1_eichler_shimura_of_congruence_and_hasse h_cong h_a
    (fun p _ hp11 => W11a1_hasse_t_of_kernelCount p hp11)

#print axioms W11a1_eichler_shimura_of_congruence_kernelCount

end Imscribing.Millennium.TrilatticeBSD
