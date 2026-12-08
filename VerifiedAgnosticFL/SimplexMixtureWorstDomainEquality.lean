import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedAgnosticFL.SimplexMixtureWorstDomainEquality

/-- Nonnegative weight on the smaller loss cannot raise a mixture above the larger loss. -/
lemma mixture_le_larger_second
    (lam1 lam2 L1 L2 : ℝ)
    (h1 : 0 ≤ lam1) (hsum : lam1 + lam2 = 1) (h : L1 ≤ L2) :
    lam1 * L1 + lam2 * L2 ≤ L2 := by
  have hL : lam1 * L1 ≤ lam1 * L2 := mul_le_mul_of_nonneg_left h h1
  have hmix : lam1 * L2 + lam2 * L2 = L2 := by
    rw [← add_mul, hsum, one_mul]
  linarith

/-- Nonnegative weight on the smaller loss cannot raise a mixture above the larger loss. -/
lemma mixture_le_larger_first
    (lam1 lam2 L1 L2 : ℝ)
    (h2 : 0 ≤ lam2) (hsum : lam1 + lam2 = 1) (h : L2 ≤ L1) :
    lam1 * L1 + lam2 * L2 ≤ L1 := by
  have hL : lam2 * L2 ≤ lam2 * L1 := mul_le_mul_of_nonneg_left h h2
  have hmix : lam1 * L1 + lam2 * L1 = L1 := by
    rw [← add_mul, hsum, one_mul]
  linarith

/-- A convex combination of two domain losses is at most the worse of the two. -/
theorem every_simplex_domain_mixture_bounded_by_max_domain_loss
    (lam1 lam2 L1 L2 : ℝ)
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (hsum : lam1 + lam2 = 1) :
    lam1 * L1 + lam2 * L2 ≤ max L1 L2 := by
  rcases le_total L1 L2 with h | h
  · rw [max_eq_right h]
    exact mixture_le_larger_second lam1 lam2 L1 L2 h1 hsum h
  · rw [max_eq_left h]
    exact mixture_le_larger_first lam1 lam2 L1 L2 h2 hsum h

end VerifiedAgnosticFL.SimplexMixtureWorstDomainEquality
