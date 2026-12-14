import Suite.PrattResumeLabelWassActualSummableS
import Suite.PrattResumeLabelPositiveBalanceKernel
import Mathlib.MeasureTheory.Function.Jacobian

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelWassTDiscrepancy (c : ℕ→ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  |prattLabelCProgressionTail c (Real.exp t*Real.log (q:ℝ)) q/c q-Real.exp (-t)|

theorem pratt_label_wass_change_of_variables (c : ℕ→ℝ) (q : ℕ)
    (hq : q.Prime) (hc : 0<c q) :
    (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassActualIntegrand c q s)) =
       ENNReal.ofReal (Real.log (q:ℝ)*c q)*
         (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c q t)) := by
  let L := Real.log (q:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hq.one_lt)
  let F (t : ℝ) := Real.exp t*L
  let S := Ioi (0:ℝ)
  let A (s : ℝ) := ENNReal.ofReal (prattLabelWassActualIntegrand c q s)
  have hDeriv (t : ℝ) (ht : t∈S) : HasDerivWithinAt F (F t) S t :=
    ((Real.hasDerivAt_exp t).mul_const L).hasDerivWithinAt
  have hInj : InjOn F S := by
    intro x hx y hy H
    have HH : Real.exp x=Real.exp y := (mul_left_inj' hL.ne').mp H
    exact Real.exp_injective HH
  have hImage : F '' S = Ioi L := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' : 1<Real.exp t := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ht
      change L<Real.exp t*L
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht' hL
    · intro hs
      have hs₀ := hL.trans hs
      have hR : 1<s/L := (lt_div_iff₀ hL).mpr (by simpa using hs)
      refine ⟨Real.log (s/L),Real.log_pos hR,?_⟩
      unfold F
      rw [Real.exp_log (div_pos hs₀ hL)]
      exact div_mul_cancel₀ _ hL.ne'
  have hSupp : (Ioi L).indicator A=A := by
    funext s
    by_cases hs : s∈Ioi L
    · rw [indicator_of_mem hs]
    · rw [indicator_of_not_mem hs]
      unfold A prattLabelWassActualIntegrand
      rw [if_neg (fun h=>hs h.2),ENNReal.ofReal_zero]
  have hRestr : (∫⁻ s in Ioi (0:ℝ),A s) = ∫⁻ s in Ioi L,A s := by
    calc
      _ = ∫⁻ s in Ioi (0:ℝ),(Ioi L).indicator A s := by rw [hSupp]
      _ = _ := by
        rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt hL))]
  have hChange := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (s:=S) measurableSet_Ioi (fun t ht=>(hDeriv t ht).hasFDerivWithinAt) hInj A
  rw [hImage] at hChange
  simp only [ContinuousLinearMap.det_one_smulRight] at hChange
  rw [hRestr,hChange,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (s:=S) measurableSet_Ioi (Eventually.of_forall ?_)
  intro t ht
  have hFt : 0<F t := mul_pos (Real.exp_pos _) hL
  have hLt : L<F t := by
    have H : F t∈F '' S := ⟨t,ht,rfl⟩
    rwa [hImage] at H
  have hQ : q.Prime ∧ Real.log (q:ℝ)<F t := ⟨hq,hLt⟩
  unfold A prattLabelWassActualIntegrand prattLabelWassTDiscrepancy
  rw [if_pos hQ,abs_of_pos hFt,←ENNReal.ofReal_mul hFt.le,
    ←ENNReal.ofReal_mul (mul_nonneg hL.le hc.le)]
  apply congrArg ENNReal.ofReal
  have hF : L/F t=Real.exp (-t) := by
    unfold F
    rw [Real.exp_neg]
    field_simp [hL.ne',(Real.exp_pos t).ne'] <;> ring
  rw [show F t*(L/F t*|prattLabelCProgressionTail c (F t) q-c q*L/F t|)=
    L*|prattLabelCProgressionTail c (F t) q-c q*Real.exp (-t)| by
      have hCancel : F t*(L/F t)=L := by field_simp [hFt.ne'] <;> ring
      have hCq : c q*L/F t=c q*Real.exp (-t) := by rw [mul_div_assoc,hF]
      rw [←mul_assoc,hCancel,hCq]]
  rw [show prattLabelCProgressionTail c (F t) q-c q*Real.exp (-t)=
      c q*(prattLabelCProgressionTail c (F t) q/c q-Real.exp (-t)) by
      field_simp [hc.ne'] <;> ring,abs_mul,abs_of_pos hc]
  unfold F
  ring

/-- The original t-coordinate weighted transport discrepancy is finite.
This is the quantitative analytic premise for the quantile coupling;
no coupled sequence on a probability space is asserted here. -/
theorem pratt_labels_wass_summable_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ q,q.Prime→0<c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      (∑' q : ℕ,if q.Prime then ENNReal.ofReal (Real.log (q:ℝ)*c q)*
        (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c q t)) else 0)<⊤ := by
  obtain ⟨c,hTc,hBound⟩:=pratt_labels_wass_actual_summable_s H
  obtain ⟨c',_,_,hPos,hTc',_⟩:=pratt_labels_positive_balance_kernel H
  have Hcc : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  refine ⟨c,hPos,hTc,?_⟩
  have hEq (q : ℕ) : (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassActualIntegrand c q s)) =
      if q.Prime then ENNReal.ofReal (Real.log (q:ℝ)*c q)*
        (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c q t)) else 0 := by
    by_cases hq : q.Prime
    · rw [if_pos hq,pratt_label_wass_change_of_variables c q hq (hPos q hq)]
    · rw [if_neg hq]
      simp [prattLabelWassActualIntegrand,hq]
  simpa only [hEq] using hBound

#print axioms pratt_labels_wass_summable_source
end
end Pratt
