import Suite.PrattResumeLabelRootModelTail
import Suite.PrattResumeLabelRenewalBounds

namespace Pratt
open MeasureTheory Set
open scoped Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_root_integral_compare (s v : ℝ) (hs : 0<s) (hsv : s≤v) :
    0≤Real.exp (-s)/s-(∫ t in s..v,Real.exp (-t)/t) ∧
      Real.exp (-s)/s-(∫ t in s..v,Real.exp (-t)/t)≤
        Real.exp (-v)/s+Real.exp (-s)/s^2 := by
  let f (t : ℝ) := Real.exp (-t)/t
  let g (t : ℝ) := Real.exp (-t)/s
  let w (t : ℝ) := (t-s)*Real.exp (-t)/s^2
  have hfc : ContinuousOn f (uIcc s v) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht=>(hs.trans_le ((uIcc_of_le hsv ▸ ht).1)).ne')
  have hgc : Continuous g := (Real.continuous_exp.comp continuous_neg).div_const _
  have hwc : Continuous w := ((continuous_id.sub continuous_const).mul
    (Real.continuous_exp.comp continuous_neg)).div_const _
  have hI₀ : IntervalIntegrable f volume s v := hfc.intervalIntegrable
  have hI₁ : IntervalIntegrable g volume s v := hgc.intervalIntegrable _ _
  have hI₂ : IntervalIntegrable w volume s v := hwc.intervalIntegrable _ _
  have hG : (∫ t in s..v,g t)=(Real.exp (-s)-Real.exp (-v))/s := by
    have H (t : ℝ) : HasDerivAt (fun t : ℝ=>-Real.exp (-t)/s) (g t) t := by
      convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg).div_const s using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) hI₁]
    ring
  have hW : (∫ t in s..v,w t)≤Real.exp (-s)/s^2 := by
    have H (t : ℝ) : HasDerivAt (fun t : ℝ=>-(t-s+1)*Real.exp (-t)/s^2) (w t) t := by
      have H₁ := (((hasDerivAt_id t).sub_const s).add_const 1).neg
      have H₂ := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      convert (H₁.mul H₂).div_const (s^2) using 1
      simp only [w,Function.comp_apply,id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) hI₂]
    have H₀ : 0≤(v-s+1)*Real.exp (-v)/s^2 := div_nonneg
      (mul_nonneg (by linarith) (Real.exp_pos _).le) (sq_nonneg _)
    rw [show -(v-s+1)*Real.exp (-v)/s^2= -((v-s+1)*Real.exp (-v)/s^2) by ring,
      show -(s-s+1)*Real.exp (-s)/s^2= -(Real.exp (-s)/s^2) by ring]
    linarith only [H₀]
  have hLocal (t : ℝ) (ht : t∈Icc s v) : f t≤g t ∧ g t-f t≤w t := by
    have ht₀ : 0<t := hs.trans_le ht.1
    have H : 1/t≤1/s := div_le_div_of_nonneg_left (by norm_num) hs ht.1
    have H₂ : 1/s-1/t≤(t-s)/s^2 := by
      rw [show 1/s-1/t=(t-s)/(s*t) by field_simp [hs.ne',ht₀.ne'] <;> ring]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.1) (by positivity)
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left ht.1 hs.le)
    unfold f g w
    exact ⟨by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (Real.exp_pos _).le,
      (show Real.exp (-t)/s-Real.exp (-t)/t=Real.exp (-t)*(1/s-1/t) by ring).le.trans
        ((mul_le_mul_of_nonneg_left H₂ (Real.exp_pos _).le).trans_eq (by ring))⟩
  have H₁ := intervalIntegral.integral_mono_on hsv hI₀ hI₁ (fun t ht=>(hLocal t ht).1)
  have H₂ := intervalIntegral.integral_mono_on hsv (hI₁.sub hI₀) hI₂ (fun t ht=>(hLocal t ht).2)
  rw [intervalIntegral.integral_sub hI₁ hI₀,hG] at H₂
  rw [hG] at H₁
  change 0≤Real.exp (-s)/s-(∫ t in s..v, f t) ∧
    Real.exp (-s)/s-(∫ t in s..v,f t)≤Real.exp (-v)/s+Real.exp (-s)/s^2
  constructor
  · have H := div_nonneg (Real.exp_pos (-v)).le hs.le
    linarith only [H,H₁,show (Real.exp (-s)-Real.exp (-v))/s=
      Real.exp (-s)/s-Real.exp (-v)/s by ring]
  · have H := H₂.trans hW
    linarith only [H,show (Real.exp (-s)-Real.exp (-v))/s=
      Real.exp (-s)/s-Real.exp (-v)/s by ring]

theorem pratt_label_root_model_summable : Summable prattLabelRootModel := by
  let P := (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter Nat.Prime
  let A := ∑ q∈P,prattLabelRootModel q
  let B := 2*(3+2*prattLabelMertensError)
  apply summable_of_sum_le (c:=A+B) pratt_label_root_model_nonneg
  intro S
  let G := S.filter (fun q=>q.Prime)
  let L := G.filter (fun q : ℕ=>Real.log (q:ℝ)≤2)
  let R := G.filter (fun q : ℕ=>¬Real.log (q:ℝ)≤2)
  have HE : (∑ q∈S,prattLabelRootModel q)=∑ q∈G,prattLabelRootModel q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hN
    exact if_neg (fun H=>hN (Finset.mem_filter.mpr ⟨hq,H⟩))
  rw [HE,←Finset.sum_filter_add_sum_filter_not G (fun q : ℕ=>Real.log (q:ℝ)≤2)]
  have hL : L⊆P := by
    intro q hq
    obtain ⟨hqG,hqL⟩ := Finset.mem_filter.mp hq
    have hqp := (Finset.mem_filter.mp hqG).2
    have H : (q:ℝ)≤Real.exp 2 := (Real.exp_log (by exact_mod_cast hqp.pos)).symm.le.trans
      (Real.exp_le_exp.mpr hqL)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos,Nat.le_floor H⟩,hqp⟩
  change (∑ q∈L,prattLabelRootModel q)+(∑ q∈R,prattLabelRootModel q)≤A+B
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hL (fun q _ _=>pratt_label_root_model_nonneg q)) ?_
  exact (pratt_label_root_model_tail_finite R 2 le_rfl (fun q hq=>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,lt_of_not_ge (Finset.mem_filter.mp hq).2⟩)).trans_eq
      (by unfold B; ring)

#print axioms pratt_label_root_integral_compare
#print axioms pratt_label_root_model_summable
end
end Pratt
