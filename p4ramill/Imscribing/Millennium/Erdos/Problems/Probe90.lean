import Mathlib

theorem probe_dist_axis : dist ((1 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) = 1 := by
  norm_num [dist_eq_norm]
