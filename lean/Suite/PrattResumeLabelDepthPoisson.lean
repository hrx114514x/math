import Mathlib.Analysis.SpecialFunctions.Exponential
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

def prattLabelPoisson (T : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-T)*T^j/(j.factorial:ℝ)

theorem pratt_label_depth_poisson_generating (T : ℝ) (z : ℂ) :
    (∑' j : ℕ,(prattLabelPoisson T j:ℂ)*z^j)=Complex.exp ((T:ℂ)*(z-1)) := by
  calc
    _ = (Real.exp (-T):ℂ)*(∑' j : ℕ,((T:ℂ)*z)^j/(j.factorial:ℂ)) := by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro j
      unfold prattLabelPoisson
      push_cast
      rw [mul_pow]
      ring
    _ = _ := by
      have e := congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℂ) (𝔸:=ℂ)) ((T:ℂ)*z)
      rw [←e,←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,←Complex.exp_add]
      congr 1
      push_cast
      ring

theorem pratt_label_depth_poisson_mass (T : ℝ) (hT : 0≤T) :
    (∀ j,0≤prattLabelPoisson T j) ∧ (∑' j,prattLabelPoisson T j)=1 := by
  have hp (j : ℕ) : 0≤prattLabelPoisson T j := by unfold prattLabelPoisson; positivity
  refine ⟨hp,?_⟩
  have h := pratt_label_depth_poisson_generating T 1
  simp only [one_pow,mul_one,sub_self,mul_zero,Complex.exp_zero] at h
  have H : ((∑' j,prattLabelPoisson T j):ℂ)=1 := by
    simpa only [Complex.ofReal_tsum] using h
  exact_mod_cast H

#print axioms pratt_label_depth_poisson_generating
#print axioms pratt_label_depth_poisson_mass
end
end Pratt
