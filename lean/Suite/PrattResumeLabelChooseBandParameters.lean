import Suite.PrattResumeLabelAllBands

namespace Pratt
theorem pratt_label_choose_band_parameters (a : ℝ) (ha : 0<a) (ha' : a<1/2) :
    ∃ C θ κ : ℝ, 2≤C ∧ 0<θ ∧ θ<1/2 ∧ 0<κ ∧ κ<min θ ((1-2*θ)/3) ∧
      a<(θ-κ)*Real.log C/Real.log (8*C) := by
  let θ := (a+1/2)/2
  have ht : a<θ := by dsimp [θ]; linarith
  have hθ : 0<θ := ha.trans ht
  have hθ' : θ<1/2 := by dsimp [θ]; linarith
  let κ := min (θ-a) ((1-2*θ)/3)/2
  have hd : 0<(1-2*θ)/3 := by linarith
  have hκ : 0<κ := div_pos (lt_min (sub_pos.mpr ht) hd) (by norm_num)
  have hκ₁ : κ<θ-a := by
    have hh := min_le_left (θ-a) ((1-2*θ)/3)
    dsimp [κ]
    linarith only [hh,sub_pos.mpr ht]
  have hκ₂ : κ<(1-2*θ)/3 := by
    have hh := min_le_right (θ-a) ((1-2*θ)/3)
    dsimp [κ]
    linarith only [hh,hd]
  let t := a*Real.log 8/(θ-κ-a)
  have hden : 0<θ-κ-a := by linarith
  have ht₀ : 0≤t := div_nonneg (mul_nonneg ha.le (Real.log_nonneg (by norm_num))) hden.le
  let C := Real.exp (t+2)
  have hC : 2≤C := by
    have H := Real.add_one_le_exp (t+2)
    change 2≤Real.exp (t+2)
    linarith
  have hC₀ : 0<C := by linarith
  have hLC : Real.log C=t+2 := Real.log_exp _
  refine ⟨C,θ,κ,hC,hθ,hθ',hκ,lt_min (by linarith) hκ₂,?_⟩
  have hLP : 0<Real.log (8*C) := Real.log_pos (by linarith)
  apply (lt_div_iff₀ hLP).mpr
  rw [Real.log_mul (by norm_num) hC₀.ne',hLC]
  have HE : t*(θ-κ-a)=a*Real.log 8 := div_mul_cancel₀ _ hden.ne'
  nlinarith only [HE,hden]

#print axioms pratt_label_choose_band_parameters
end Pratt
