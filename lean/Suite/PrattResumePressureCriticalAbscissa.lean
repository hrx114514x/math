import Suite.PrattResumePressureCriticalMomentLiminf

namespace Pratt
open Filter
noncomputable section

/-- The genuine extended nonnegative exponential-moment boundary
from the source. Summability, not an always-defined real tsum, is
the requirement at the chosen logarithmic exponent. -/
def prattExponentialMomentBoundary : EReal :=
  sSup ((fun t : ℝ => (t:EReal)) ''
    {t : ℝ | 0≤t ∧ ∃ σ>0, Summable (prattCriticalMomentTerm t σ)})

theorem prattExponentialMomentBoundary_le_lambda (A : ℝ) :
    prattExponentialMomentBoundary≤prattCriticalLambda A := by
  apply sSup_le
  rintro x ⟨t,⟨ht,σ,hσ,hS⟩,rfl⟩
  exact pratt_critical_lambda_ge_moment A t σ ht hσ.le hS

theorem pratt_critical_lambda_antitone (A B : ℝ) (hAB : A≤B) :
    prattCriticalLambda B≤prattCriticalLambda A := by
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
  have HM := prattCriticalSeedMass_mono h hh A B hAB
  have hA0 : 0≤prattCriticalSeedMass A h := by
    unfold prattCriticalSeedMass
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  by_cases ha : prattCriticalSeedMass A h=0
  · simp [prattCriticalRate,ha]
  have hA : 0<prattCriticalSeedMass A h := lt_of_le_of_ne hA0 (fun e => ha e.symm)
  have hB := hA.trans_le HM
  simp only [prattCriticalRate,if_neg ha,if_neg hB.ne']
  have he := neg_le_neg (Real.log_le_log hA HM)
  have hr := div_le_div_of_nonneg_right he (by positivity : 0≤(h:ℝ))
  exact_mod_cast hr

#print axioms prattExponentialMomentBoundary_le_lambda
#print axioms pratt_critical_lambda_antitone
end
end Pratt
