import Suite.FranklV10MaskedTheorem

namespace FranklV10MaskedAggregate
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedJensen FranklV10MaskedTheorem
noncomputable section
variable {I J : Type*}

/-- A single actual finite posterior cell, including small first-coordinate
forecasts via the continuously varying optimal cutoff coefficient. -/
theorem conditional_mask_smooth (S : Finset I) (w v : I→ℝ) {a b x : ℝ}
    (hw : ∀ i∈S,0≤w i) (hW : ∑ i∈S,w i=1)
    (hv : ∀ i∈S,v i∈Icc (0:ℝ) 1) (ha : 0≤a) (ha' : a≤1)
    (hb : 0<b) (hb' : b<1) (hx : 0≤x) (hx' : x≤1) :
    let z := ∑ i∈S,w i*v i
    bitEntropy (x*z)-(∑ i∈S,w i*bitEntropy (x*v i)) ≥
      maskC a b*x*(bitEntropy z-(∑ i∈S,w i*bitEntropy (v i))-(∑ i∈S,w i*tailKL b (v i))
        -(log 2)*(b*max (a-x) 0/(1-b*x))) := by
  classical
  dsimp only
  let z := ∑ i∈S,w i*v i
  by_cases hax : a≤x
  · have hh := conditional_mask_jensen S w v x (maskC a b) b hw hW hv hx
      (maskC_nonneg ha ha' hb.le hb') hb hb' (truncated_concave ha hax hx' hb hb')
    simpa only [max_eq_right (sub_nonpos.mpr hax),mul_zero,zero_div,sub_zero] using hh
  · have hxa : x≤a := (lt_of_not_ge hax).le
    have hh := conditional_mask_jensen S w v x (maskC x b) b hw hW hv hx
      (maskC_nonneg hx hx' hb.le hb') hb hb' (truncated_concave hx le_rfl hx' hb hb')
    have hz₀ : 0≤z := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hv i hi).1)
    have hz₁ : z≤1 := by
      calc
        _ ≤ ∑ i ∈ S,w i*1 := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi).2 (hw i hi))
        _ = _ := by simpa
    have hH : bitEntropy z-(∑ i∈S,w i*bitEntropy (v i))≤log 2 :=
      (sub_le_self _ (sum_nonneg (fun i hi => mul_nonneg (hw i hi)
        (bit_entropy_nonneg (hv i hi).1 (hv i hi).2)))).trans (bit_entropy_le_log_two hz₀ hz₁)
    have hB : 0≤∑ i∈S,w i*tailKL b (v i) := sum_nonneg (fun i hi =>
      mul_nonneg (hw i hi) (tailKL_nonneg hb hb' (hv i hi).1 (hv i hi).2))
    have hcut := continuous_cutoff_transfer ha ha' hb.le hb' hx hxa hH hB
    rw [max_eq_left (sub_nonneg.mpr hxa)]
    exact hcut.trans hh

/-- Average the per-cell quantitative correction and the independent base
bound. The outer cell weights may include both sites and history events. -/
theorem sum_mask_positive (T : Finset J) (w x gain gap tail loss : J→ℝ) {c H G : ℝ}
    (hw : ∀ j∈T,0≤w j) (hc : 0≤c) (h₀ : G≤H)
    (hsum : G+∑ j∈T,w j*gain j≤H)
    (hlocal : ∀ j∈T,c*x j*(gap j-tail j-loss j)≤gain j) :
    G+c*max ((∑ j∈T,w j*x j*gap j)-(∑ j∈T,w j*x j*tail j)
      -(∑ j∈T,w j*x j*loss j)) 0≤H := by
  have hh := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hlocal j hj) (hw j hj))
  have he (j : J) : w j * (c * x j * (gap j - tail j - loss j)) =
      c*(w j*x j*gap j-w j*x j*tail j-w j*x j*loss j) := by ring
  simp_rw [he] at hh
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at hh
  by_cases h : 0≤(∑ j∈T,w j*x j*gap j)-(∑ j∈T,w j*x j*tail j)-(∑ j∈T,w j*x j*loss j)
  · rw [max_eq_left h]
    linarith only [hh,hsum]
  · simpa only [max_eq_right (le_of_not_ge h),mul_zero,add_zero] using h₀

end
end FranklV10MaskedAggregate
#print axioms FranklV10MaskedAggregate.conditional_mask_smooth
#print axioms FranklV10MaskedAggregate.sum_mask_positive
