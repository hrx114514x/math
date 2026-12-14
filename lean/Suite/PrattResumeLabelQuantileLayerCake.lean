import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000

def prattThresholdMismatch (A B : ℝ→ℝ) (u t : ℝ) : ℝ≥0∞ :=
  if (t<A u ∧ B u≤t) ∨ (t<B u ∧ A u≤t) then 1 else 0

theorem pratt_threshold_mismatch_measurable (A B : ℝ→ℝ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (Function.uncurry (prattThresholdMismatch A B)) := by
  have MA : Measurable (fun x : ℝ×ℝ=>A x.1) := hA.comp measurable_fst
  have MB : Measurable (fun x : ℝ×ℝ=>B x.1) := hB.comp measurable_fst
  have HS : MeasurableSet {x : ℝ×ℝ | (x.2<A x.1 ∧ B x.1≤x.2) ∨ (x.2<B x.1 ∧ A x.1≤x.2)} :=
    ((measurableSet_lt measurable_snd MA).inter (measurableSet_le MB measurable_snd)).union
      ((measurableSet_lt measurable_snd MB).inter (measurableSet_le MA measurable_snd))
  exact measurable_const.ite HS measurable_const

theorem pratt_threshold_mismatch_length (A B : ℝ→ℝ) (u : ℝ) (hA : 0≤A u) (hB : 0≤B u) :
    (∫⁻ t in Ioi (0:ℝ),prattThresholdMismatch A B u t)=ENNReal.ofReal |A u-B u| := by
  let a := A u
  let b := B u
  have hEq (t : ℝ) :
      prattThresholdMismatch A B u t=(Ico (min a b) (max a b)).indicator (fun _=>1) t := by
    unfold prattThresholdMismatch
    change (if (t<a ∧ b≤t) ∨ (t<b ∧ a≤t) then 1 else 0)=_
    by_cases H : a≤b
    · rw [min_eq_left H,max_eq_right H]
      by_cases h : t∈Ico a b
      · rw [indicator_of_mem h,if_pos (Or.inr ⟨h.2,h.1⟩)]
      · rw [indicator_of_not_mem h,if_neg]
        rintro (h'|h')
        · exact not_lt_of_ge (H.trans h'.2) h'.1
        · exact h ⟨h'.2,h'.1⟩
    · have H' := le_of_not_ge H
      rw [min_eq_right H',max_eq_left H']
      by_cases h : t∈Ico b a
      · rw [indicator_of_mem h,if_pos (Or.inl ⟨h.2,h.1⟩)]
      · rw [indicator_of_not_mem h,if_neg]
        rintro (h'|h')
        · exact h ⟨h'.2,h'.1⟩
        · exact not_lt_of_ge (H'.trans h'.2) h'.1
  simp_rw [hEq]
  rw [lintegral_indicator measurableSet_Ico,lintegral_const,one_mul,Measure.restrict_restrict measurableSet_Ico,
    Measure.restrict_apply_univ]
  have hAE : (Ico (min a b) (max a b)∩Ioi (0:ℝ) : Set ℝ)=ᵐ[volume]
      (Ico (min a b) (max a b) : Set ℝ) := by
    filter_upwards [(Set.countable_singleton (0:ℝ)).ae_not_mem volume] with t ht
    apply propext
    constructor
    · exact And.left
    · intro H
      have HT : 0≤t := (le_min hA hB).trans H.1
      exact ⟨H,lt_of_le_of_ne HT (fun h=>ht (Set.mem_singleton_iff.mpr h.symm))⟩
  rw [measure_congr hAE,Real.volume_Ico]
  congr 1
  by_cases H : a≤b
  · rw [max_eq_right H,min_eq_left H]
    change b-a=|a-b|
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr H)]
  · have H' := le_of_not_ge H
    rw [max_eq_left H',min_eq_right H']
    change a-b=|a-b|
    rw [abs_of_nonneg (sub_nonneg.mpr H')]

/-- Layer-cake identity for a pair of nonnegative coupled values. -/
theorem pratt_quantile_layer_cake (A B : ℝ→ℝ) (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ u∈Ioo (0:ℝ) 1,0≤A u) (hB₀ : ∀ u∈Ioo (0:ℝ) 1,0≤B u) :
    (∫⁻ u in Ioo (0:ℝ) 1,ENNReal.ofReal |A u-B u|)=
       ∫⁻ t in Ioi (0:ℝ),∫⁻ u in Ioo (0:ℝ) 1,prattThresholdMismatch A B u t := by
  have H : (∫⁻ u in Ioo (0:ℝ) 1,ENNReal.ofReal |A u-B u|)=
      ∫⁻ u in Ioo (0:ℝ) 1,∫⁻ t in Ioi (0:ℝ),prattThresholdMismatch A B u t := by
    refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall ?_)
    intro u hu
    exact (pratt_threshold_mismatch_length A B u (hA₀ u hu) (hB₀ u hu)).symm
  rw [H]
  exact lintegral_lintegral_swap (pratt_threshold_mismatch_measurable A B hA hB).aemeasurable

#print axioms pratt_quantile_layer_cake
end
end Pratt
