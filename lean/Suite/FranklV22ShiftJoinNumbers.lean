import Suite.FranklV22ShiftKernelJensen
import Suite.FranklV10MaskedLogCertificate

namespace FranklV22ShiftJoinNumbers
open Real Finset FranklV10MaskedLogCertificate FranklV22ShiftKernelJensen
open FranklV22ShiftEntropyConcave

noncomputable def theta : ℝ := (1/2-0.6112^2)/(0.6112-0.6112^2)-0.014
noncomputable def mu : ℝ := theta*0.6112+(1-theta)*0.39
noncomputable def kappa : ℝ := (log (1-0.39)-log 0.39)-(log (1-mu)-log mu)

theorem kappa_enclosure : (0.46:ℝ)<kappa ∧ kappa<0.47 := by
  have h₁ := log_enclosure_of_one_le (z:=61/39) (by norm_num) 5
  have h₂ := log_enclosure_of_one_le (z:=14637316451/14370808549) (by norm_num) 4
  norm_num [oddPartial,oddTerm,oddTailBound,sum_range_succ] at h₁ h₂
  have e₁ : Real.log (1-0.39)-Real.log 0.39 = Real.log (61/39) := by
    rw [←Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have e₂ : log mu-log (1-mu)=log (14637316451/14370808549) := by
    rw [←Real.log_div (by norm_num [mu,theta]) (by norm_num [mu,theta])]
    norm_num [mu,theta]
  have e : kappa = log (61/39)+log (14637316451/14370808549) := by
    unfold kappa
    linarith only [e₁,e₂]
  rw [e]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem join_kernel_gt : (0.38:ℝ)<kfun kappa 0.4 := by
  have h₁ := log_enclosure_of_one_le (z:=5/2) (by norm_num) 5
  have h₂ := log_enclosure_of_one_le (z:=5/3) (by norm_num) 5
  norm_num [oddPartial,oddTerm,oddTailBound,sum_range_succ] at h₁ h₂
  have e₁ : log 0.4 = -log (5/2) := by
    rw [←log_inv]
    norm_num
  have e₂ : log (1-0.4) = -log (5/3) := by
    rw [←log_inv]
    norm_num
  unfold kfun h
  rw [e₁,e₂]
  linarith only [h₁.1,h₂.1,kappa_enclosure.2]

theorem join_slope_negative : log (1-0.4)-log 0.4-kappa<0 := by
  have h₁ := log_enclosure_of_one_le (z:=3/2) (by norm_num) 5
  norm_num [oddPartial,oddTerm,oddTailBound,sum_range_succ] at h₁
  have e₁ : log (1-0.4)-log 0.4 = log (3/2) := by
    rw [←log_div (by norm_num) (by norm_num)]
    norm_num
  rw [e₁]
  linarith only [h₁.2,kappa_enclosure.1]

end FranklV22ShiftJoinNumbers
#print axioms FranklV22ShiftJoinNumbers.join_kernel_gt
#print axioms FranklV22ShiftJoinNumbers.join_slope_negative
