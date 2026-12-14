import Suite.PrattV40QuantitativeActualStageCountableUnion

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

theorem actual_old_deficiency_two_classes {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (h : ℕ) (b : Pratt.PrattFKLState P) (A c η : ℝ)
    (hA : 0 < A) (hc : c ≤ 1) (hη : c ≤ η)
    (E F : SmoothHistory P hP h b → Prop)
    (hE : (∑' t, if E t then smoothHistoryWeight hP h b t else 0) ≤
      ENNReal.ofReal (Real.exp (-((h:ℝ)/A)))) 
    (hF : (∑' t, if F t then smoothHistoryWeight hP h b t else 0) ≤
      ENNReal.ofReal (Real.exp (-(η*(h:ℝ)/A)))) :
    (∑' t, if E t ∨ F t then smoothHistoryWeight hP h b t else 0) ≤
      ENNReal.ofReal (2*Real.exp (-(c*(h:ℝ)/A))) := by
  let ρ := smoothHistoryWeight hP h b
  have hp (t : SmoothHistory P hP h b) :
      (if E t ∨ F t then ρ t else 0) ≤
      (if E t then ρ t else 0) + (if F t then ρ t else 0) := by
    by_cases eh : E t <;> by_cases fh : F t <;> simp [eh,fh,le_add_self]
  refine (ENNReal.tsum_le_tsum hp).trans ?_
  rw [ENNReal.tsum_add]
  have hH : 0 ≤ (h:ℝ)/A := by positivity
  have h1 := mul_le_mul_of_nonneg_right hc hH
  have h2 := mul_le_mul_of_nonneg_right hη hH
  have hh1 : -((h:ℝ)/A) ≤ -(c*(h:ℝ)/A) := by
    rw [one_mul] at h1
    rw [mul_div_assoc]
    exact neg_le_neg h1
  have hh2 : -(η*(h:ℝ)/A) ≤ -(c*(h:ℝ)/A) := by
    rw [mul_div_assoc,mul_div_assoc]
    exact neg_le_neg h2
  have he := hE.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh1))
  have hf := hF.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh2))
  refine (add_le_add he hf).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

#print axioms actual_old_deficiency_two_classes
end
end QuantitativePratt
