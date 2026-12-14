import Suite.PrattResumeLabelRootModelTail
import Suite.PrattResumeLabelMertensPartialSummation

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 3000000

private theorem pratt_label_inverse_cube_primitive (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ t in a..b,2/t^3)=1/a^2-1/b^2 := by
  have H (t : ℝ) (ht : t∈uIcc a b) :
      HasDerivAt (fun v : ℝ=>-v⁻¹^2) (2/t^3) t := by
    have h₀ := (ha.trans_le ((uIcc_of_le hab ▸ ht).1)).ne'
    convert (((hasDerivAt_inv h₀).pow 2).neg) using 1
    field_simp [h₀] <;> ring
  have HC : ContinuousOn (fun t : ℝ=>2/t^3) (uIcc a b) :=
    continuousOn_const.div (continuous_pow 3).continuousOn
      (fun t ht=>pow_ne_zero _ (ha.trans_le ((uIcc_of_le hab ▸ ht).1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H HC.intervalIntegrable]
  simp only [one_div,inv_pow]
  ring

private theorem pratt_label_inverse_cube_step (a b c w : ℝ)
    (ha : 0<a) (hab : a≤b) (hc : c≤b) :
    (∫ t in a..b,(Ici c).indicator (fun v=>w*(2/v^3)) t)=
      w*(1/(max a c)^2-1/b^2) := by
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have E : Ici c∩Icc a b=Icc (max a c) b := by
    ext t; simp only [mem_inter_iff,mem_Ici,mem_Icc,max_le_iff]; tauto
  rw [E,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (max_le hab hc),
    intervalIntegral.integral_const_mul,pratt_label_inverse_cube_primitive _ _
      (ha.trans_le (le_max_left _ _)) (max_le hab hc)]

theorem pratt_label_inverse_log_sq_partial_sum (P : Finset ℕ) (W : ℕ→ℝ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b)
    (hP : ∀ p∈P,1<p ∧ Real.log (p:ℝ)≤b) :
    (∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),W p/(Real.log (p:ℝ))^2)=
      prattLabelStepPrefix P W b/b^2-prattLabelStepPrefix P W a/a^2+
        (∫ t in a..b,prattLabelStepPrefix P W t*(2/t^3)) := by
  let f (p : ℕ) (t : ℝ) := (Ici (Real.log (p:ℝ))).indicator (fun t=>W p*(2/t^3)) t
  have hIntl : (∫ t in a..b,prattLabelStepPrefix P W t*(2/t^3)) =
      ∑ p∈P,W p*(1/(max a (Real.log (p:ℝ)))^2-1/b^2) := by
    have E (t : ℝ) : prattLabelStepPrefix P W t*(2/t^3)=∑ p∈P,f p t := by
      unfold prattLabelStepPrefix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases H : Real.log (p:ℝ)≤t
      · rw [if_pos H,show f p t=W p*(2/t^3) from Set.indicator_of_mem H _]
      · rw [if_neg H,show f p t=0 from Set.indicator_of_not_mem H _,zero_mul]
    simp_rw [E]
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl (fun p hp=>pratt_label_inverse_cube_step a b _ _ ha hab (hP p hp).2)
    · intro p hp
      have H : ContinuousOn (fun t : ℝ=>W p*(2/t^3)) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact continuousOn_const.mul (continuousOn_const.div (continuous_pow 3).continuousOn
          (fun t ht=>pow_ne_zero _ (ha.trans_le ht.1).ne'))
      exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp H.intervalIntegrable).indicator measurableSet_Ici)
  rw [hIntl,Finset.sum_filter]
  unfold prattLabelStepPrefix
  rw [Finset.sum_div,Finset.sum_div,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [if_pos (hP p hp).2]
  by_cases H : a<Real.log (p:ℝ)
  · rw [if_pos H,if_neg (not_le.mpr H),max_eq_right H.le]
    ring
  · rw [if_neg H,if_pos (le_of_not_gt H),max_eq_left (le_of_not_gt H)]
    ring

theorem pratt_label_root_model_true_band (a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    let S := ((Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime).filter (fun p : ℕ=>a<Real.log (p:ℝ))
    |(∑ p∈S,prattLabelRootModel p)-(1/a-1/b)|≤
      3*prattLabelMertensError/a^2 := by
  dsimp only
  let P := (Finset.Icc 1 ⌊Real.exp b⌋₊).filter Nat.Prime
  let W (p : ℕ) := Real.log (p:ℝ)/(p:ℝ)
  let W' (t : ℝ) := prattLabelStepPrefix P W t
  let E := prattLabelMertensError
  have hE : 0≤E := pratt_label_mertens_error_nonneg
  have ha₀ : 0<a := by linarith
  have hb₀ : 0<b := ha₀.trans_le hab
  have hP (p : ℕ) (hp : p∈P) : 1<p ∧ Real.log (p:ℝ)≤b := by
    obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
    have H := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hpI).2
    exact ⟨hpP.one_lt,by simpa only [Real.log_exp] using (Real.log_le_log (by exact_mod_cast hpP.pos) H)⟩
  have H₀ := pratt_label_inverse_log_sq_partial_sum P W a b ha₀ hab hP
  have hM (t : ℝ) (ht : t∈Icc a b) : |W' t-t|≤E := by
    rw [show W' t=prattLabelPrimeLogRealPrefix t from pratt_label_mertens_profile_restriction _ _ ht.2]
    exact pratt_label_mertens_real_profile t (ha.trans ht.1)
  have hSum :
      (∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),prattLabelRootModel p)=
        W' b/b^2-W' a/a^2+(∫ t in a..b,W' t*(2/t^3)) := by
    change _=_+_
    rw [←H₀]
    apply Finset.sum_congr rfl
    intro p hp
    have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hqp : (0:ℝ)<p := by exact_mod_cast hpP.pos
    have hqL : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hpP.one_lt)
    unfold prattLabelRootModel W
    rw [if_pos hpP]
    field_simp [hqp.ne',hqL.ne'] <;> ring_nf <;> simp
  have hInt : IntervalIntegrable (fun t : ℝ=>W' t*(2/t^3)) volume a b := by
    let f (p : ℕ) (t : ℝ) := (Ici (Real.log (p:ℝ))).indicator (fun t=>W p*(2/t^3)) t
    have H (t : ℝ) : W' t*(2/t^3)=∑ p∈P,f p t := by
      unfold W' prattLabelStepPrefix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : Real.log (p:ℝ)≤t
      · rw [if_pos h,show f p t=W p*(2/t^3) from Set.indicator_of_mem h _]
      · rw [if_neg h,show f p t=0 from Set.indicator_of_not_mem h _,zero_mul]
    simp_rw [H]
    have HF : IntervalIntegrable (∑ p∈P,f p) volume a b := by
      apply IntervalIntegrable.sum P
      intro p hp
      have H : ContinuousOn (fun t : ℝ=>W p*(2/t^3)) (uIcc a b) :=
        continuousOn_const.mul (continuousOn_const.div (continuous_pow 3).continuousOn
          (fun t ht=>pow_ne_zero _ (ha₀.trans_le ((uIcc_of_le hab ▸ ht).1)).ne'))
      exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp H.intervalIntegrable).indicator measurableSet_Ici)
    convert HF using 1
    ext t
    rw [Finset.sum_apply]
  have hBase : (∫ t in a..b,t*(2/t^3))=2*(1/a-1/b) := by
    have HE : (∫ t in a..b,t*(2/t^3))=∫ t in a..b,2*(1/t^2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht₀ : 0<t := ha₀.trans_le ((uIcc_of_le hab ▸ ht).1)
      field_simp [ht₀.ne'] <;> ring
    rw [HE,intervalIntegral.integral_const_mul,pratt_label_integral_inverse_square _ _ ha₀ hab]
  have hBaseI : IntervalIntegrable (fun t : ℝ=>t*(2/t^3)) volume a b :=
    (continuousOn_id.mul (continuousOn_const.div (continuous_pow 3).continuousOn
      (fun t ht=>pow_ne_zero _ (ha₀.trans_le ((uIcc_of_le hab ▸ ht).1)).ne'))).intervalIntegrable
  have hIntErr :
      |(∫ t in a..b,W' t*(2/t^3))-(∫ t in a..b,t*(2/t^3))|≤E*(1/a^2-1/b^2) := by
    rw [←intervalIntegral.integral_sub hInt hBaseI,intervalIntegral.integral_of_le hab]
    refine abs_integral_le_integral_abs.trans ?_
    have HC : IntervalIntegrable (fun t : ℝ=>E*(2/t^3)) volume a b :=
      (continuousOn_const.mul (continuousOn_const.div (continuous_pow 3).continuousOn
        (fun t ht=>pow_ne_zero _ (ha₀.trans_le ((uIcc_of_le hab ▸ ht).1)).ne'))).intervalIntegrable
    refine (setIntegral_mono_on (hInt.sub hBaseI).1.abs HC.1 measurableSet_Ioc (fun t ht=>?_)).trans_eq ?_
    · rw [←sub_mul,abs_mul,abs_of_nonneg (show 0≤2/t^3 by have ht₀ := ha₀.trans ht.1; positivity)]
      exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le,ht.2⟩) (by have ht₀ := ha₀.trans ht.1; positivity)
    · rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,
        pratt_label_inverse_cube_primitive _ _ ha₀ hab]
  have haE : |(W' a-a)/a^2|≤E/a^2 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos ha₀)]
    exact div_le_div_of_nonneg_right (hM a ⟨le_rfl,hab⟩) (sq_nonneg _)
  have hbE : |(W' b-b)/b^2|≤E/b^2 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hb₀)]
    exact div_le_div_of_nonneg_right (hM b ⟨hab,le_rfl⟩) (sq_nonneg _)
  rw [hSum]
  rw [show W' b/b^2-W' a/a^2+(∫ t in a..b,W' t*(2/t^3))-(1/a-1/b)=
    ((W' b-b)/b^2-(W' a-a)/a^2)+((∫ t in a..b,W' t*(2/t^3))-(∫ t in a..b,t*(2/t^3))) by
      rw [hBase]
      field_simp [ha₀.ne',hb₀.ne'] <;> ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hbE haE)) hIntErr).trans ?_)
  calc
    _ = 2*E/a^2 := by ring
    _ ≤ 3*E/a^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

#print axioms pratt_label_root_model_true_band
end
end Pratt
