import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedAgnosticFL.ChiSquareSkewnessSamplePenalty

/-- Cross-multiplied skewness gap on the two-point simplex is a square. -/
lemma skewness_gap_identity
    (lam1 lam2 p1 p2 : ℝ)
    (hp : p1 + p2 = 1) (hl : lam1 + lam2 = 1) :
    lam1 ^ 2 * p2 + lam2 ^ 2 * p1 - p1 * p2 = (lam1 - p1) ^ 2 := by
  have hp2 : p2 = 1 - p1 := by linarith
  have hl2 : lam2 = 1 - lam1 := by linarith
  rw [hp2, hl2]
  ring

/-- The skewness factor equals `1` when the weights are the empirical proportions. -/
lemma skewness_factor_eq_one_at_empirical_proportions
    (p1 p2 : ℝ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp : p1 + p2 = 1) :
    p1 ^ 2 / p1 + p2 ^ 2 / p2 = 1 := by
  have hp1ne : p1 ≠ 0 := ne_of_gt hp1
  have hp2ne : p2 ≠ 0 := ne_of_gt hp2
  field_simp [hp1ne, hp2ne]
  linarith

/-- Cauchy--Schwarz skewness factor: `∑ λₖ² / pₖ ≥ 1` on the two-point probability simplex,
with equality when `λ = p`. -/
theorem skewness_factor_at_least_one_and_attained_at_empirical_proportions
    (lam1 lam2 p1 p2 : ℝ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp : p1 + p2 = 1) (hl : lam1 + lam2 = 1) :
    1 ≤ lam1 ^ 2 / p1 + lam2 ^ 2 / p2 := by
  have hp1ne : p1 ≠ 0 := ne_of_gt hp1
  have hp2ne : p2 ≠ 0 := ne_of_gt hp2
  have hnum : 0 ≤ lam1 ^ 2 * p2 + lam2 ^ 2 * p1 - p1 * p2 := by
    rw [skewness_gap_identity lam1 lam2 p1 p2 hp hl]
    exact sq_nonneg (lam1 - p1)
  have hden : 0 < p1 * p2 := mul_pos hp1 hp2
  have hdiv : 0 ≤ (lam1 ^ 2 * p2 + lam2 ^ 2 * p1 - p1 * p2) / (p1 * p2) :=
    div_nonneg hnum (le_of_lt hden)
  have hrewrite :
      (lam1 ^ 2 * p2 + lam2 ^ 2 * p1 - p1 * p2) / (p1 * p2) =
        lam1 ^ 2 / p1 + lam2 ^ 2 / p2 - 1 := by
    field_simp [hp1ne, hp2ne]
  nlinarith

end VerifiedAgnosticFL.ChiSquareSkewnessSamplePenalty
