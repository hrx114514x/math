import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22ShiftKernelJensen

namespace FranklV22ShiftAnalyticKappa
open Real FranklV22ShiftRatLog FranklV22ShiftRatEntropy
open FranklV22ShiftJoinNumbers FranklV22ShiftKernelJensen
def q₁ : ℚ := 61/39
def q₂ : ℚ := 14637316451/14370808549
def kLo : ℚ := lower q₁+lower q₂
def kHi : ℚ := upper q₁+upper q₂

theorem kappa_real : kappa=log (q₁:ℝ)+log (q₂:ℝ) := by
  have e₁ : Real.log (1-0.39)-Real.log 0.39 = Real.log (q₁:ℝ) := by
    rw [←Real.log_div (by norm_num) (by norm_num)]
    norm_num [q₁]
  have e₂ : log mu-log (1-mu)=log (q₂:ℝ) := by
    rw [←Real.log_div (by norm_num [mu,theta]) (by norm_num [mu,theta])]
    norm_num [mu,theta,q₂]
  unfold kappa
  linarith only [e₁,e₂]

theorem valid_q₁ : validLog q₁ := by native_decide
theorem valid_q₂ : validLog q₂ := by native_decide

theorem kappa_enclosure : (kLo:ℝ)≤kappa ∧ kappa≤(kHi:ℝ) := by
  have h₁ := directed_log q₁ valid_q₁.1 valid_q₁.2
  have h₂ := directed_log q₂ valid_q₂.1 valid_q₂.2
  rw [kappa_real]
  unfold kLo kHi
  push_cast
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

def FLo (z : ℚ) : ℚ := Hlo z-z*kHi
def FHi (z : ℚ) : ℚ := Hhi z-z*kLo

theorem bounded_F (z : ℚ) (hz : 0≤z) (hv : valid z) :
    (FLo z:ℝ)≤kfun kappa (z:ℝ) ∧ kfun kappa (z:ℝ)≤(FHi z:ℝ) := by
  have hh := bounded_h z hv
  have hz' : (0:ℝ)≤(z:ℝ) := by exact_mod_cast hz
  unfold FLo FHi kfun
  push_cast
  rw [mul_comm kappa (z:ℝ)]
  exact ⟨sub_le_sub hh.1 (mul_le_mul_of_nonneg_left kappa_enclosure.2 hz'),
    sub_le_sub hh.2 (mul_le_mul_of_nonneg_left kappa_enclosure.1 hz')⟩

end FranklV22ShiftAnalyticKappa
#print axioms FranklV22ShiftAnalyticKappa.bounded_F
