import Imscribing.Uroboraeus.GaussianMoatResolution

open ImscribingMoat

-- 1. Inspect the exact definitions of normSq, distSq, IsGaussianPrime, and IsPrimeChain
#print GInt.normSq
#print GInt.distSq
#print GInt.IsGaussianPrime
#print IsPrimeChain

-- 2. Sanity-check that 0 and units (1, i) are NOT Gaussian primes
example : ¬ (GInt.mk 0 0).IsGaussianPrime := by decide
example : ¬ (GInt.mk 1 0).IsGaussianPrime := by decide
example : ¬ (GInt.mk 0 1).IsGaussianPrime := by decide

-- 3. Sanity-check that 1 + i IS a Gaussian prime and distSq computes standard Euclidean squared norm
example : (GInt.mk 1 1).IsGaussianPrime :=
  GInt.isGaussianPrime_of_NatPrime_normSq (by decide)

example : (GInt.mk 1 1).distSq (GInt.mk 4 5) = 25 := rfl
