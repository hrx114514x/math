import Mathlib.Tactic
namespace Pratt
noncomputable section

theorem pratt_label_choose_bootstrap_contract (d : ℝ) (hd : 0<d) :
    ∃ ℓ ν T : ℝ, 0<ℓ ∧ ℓ<1 ∧ 0<ν ∧ 0<T ∧
      ∀ U₀, T≤U₀ → (1+ν)/ℓ*(1+1/U₀)/(1+d)+(1+ν)*ν<1 := by
  let η := min (1/10:ℝ) (d/(20*(1+d)))
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη₁ : η≤1/10 := min_le_left _ _
  have hdη : η*(20*(1+d))≤d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨1-η,η,1/η,by linarith,by linarith,hη,by positivity,?_⟩
  intro U hU
  have hU₀ : 0<U := (one_div_pos.mpr hη).trans_le hU
  have hInv : 1/U≤η := by
    have hh := one_div_le_one_div_of_le (one_div_pos.mpr hη) hU
    simpa only [one_div,inv_inv] using hh
  have hℓ : 0<1-η := by linarith
  have hM : (1+η)/(1-η)≤1+3*η := by
    apply (div_le_iff₀ hℓ).mpr
    nlinarith only [mul_nonneg hη.le (show 0≤1-3*η by linarith)]
  have hP : (1+η)/(1-η)*(1+1/U)≤1+5*η := by
    refine (mul_le_mul hM (show 1+1/U≤1+η by linarith) (by positivity) (by positivity)).trans ?_
    nlinarith only [mul_nonneg hη.le (show 0≤1-3*η by linarith)]
  have hQ : (1+η)*η≤2*η := by nlinarith only [mul_nonneg hη.le (show 0≤1-η by linarith)]
  have hD : 0<1+d := by positivity
  have hR : (1+5*η)/(1+d)+2*η<1 := by
    have hηD : η≤η*(1+d) := by nlinarith only [mul_nonneg hη.le hd.le]
    have hh : (1+5*η)/(1+d) < 1-2*η := by
      apply (div_lt_iff₀ hD).mpr
      nlinarith only [hdη,hηD,hd]
    linarith
  exact (add_le_add (div_le_div_of_nonneg_right hP hD.le) hQ).trans_lt hR

#print axioms pratt_label_choose_bootstrap_contract
end
end Pratt
