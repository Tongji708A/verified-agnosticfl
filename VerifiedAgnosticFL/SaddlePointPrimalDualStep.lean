import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedAgnosticFL.SaddlePointPrimalDualStep

/-- One dual-ascent step widens the multiplier gap by `gamma * (L2 - L1)`. -/
lemma dual_ascent_gap_equals_gamma_loss_gap
    (lam1 lam2 gamma L1 L2 : ℝ) :
    ((lam2 + gamma * L2) - (lam1 + gamma * L1)) - (lam2 - lam1) =
      gamma * (L2 - L1) := by
  linarith

/-- A positive step size and a strictly worse loss make that gap increment positive. -/
lemma gamma_loss_gap_pos
    (gamma L1 L2 : ℝ) (hgamma : 0 < gamma) (hL : L1 < L2) :
    0 < gamma * (L2 - L1) := by
  have hdiff : 0 < L2 - L1 := by linarith
  exact mul_pos hgamma hdiff

/-- Dual ascent adds `gamma * L` to each multiplier, so the gap between the
worse domain and the better domain strictly increases. -/
theorem dual_ascent_increases_relative_weight_of_worse_domain
    (lam1 lam2 gamma L1 L2 : ℝ)
    (hgamma : 0 < gamma) (hL : L1 < L2) :
    lam2 - lam1 < (lam2 + gamma * L2) - (lam1 + gamma * L1) := by
  have hgap := dual_ascent_gap_equals_gamma_loss_gap lam1 lam2 gamma L1 L2
  have hpos := gamma_loss_gap_pos gamma L1 L2 hgamma hL
  linarith

end VerifiedAgnosticFL.SaddlePointPrimalDualStep
