import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace VerifiedAgnosticFL.AgnosticFLSoundnessExtractor

/-- A `99:1` empirical mixture of domain losses `0` and `1` has aggregate loss `1/100`. -/
lemma empirical_mixture_loss_is_one_percent :
    (99 / 100 : ℚ) * 0 + (1 / 100) * 1 = 1 / 100 := by
  norm_num

/-- The worse of the two domain losses is the minority-domain loss `1`. -/
lemma minority_domain_loss_is_total :
    max (0 : ℚ) 1 = 1 := by
  norm_num

/-- ICML'19 counterexample: a `99:1` empirical mixture has aggregate loss `1/100`
while the minority deployment domain has loss `1`. -/
theorem empirical_union_erm_hides_100pct_failure_on_minority_deployment_domain :
    (99 / 100 : ℚ) * 0 + (1 / 100) * 1 = 1 / 100 ∧ max (0 : ℚ) 1 = 1 := by
  norm_num

end VerifiedAgnosticFL.AgnosticFLSoundnessExtractor
