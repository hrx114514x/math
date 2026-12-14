import Suite.PPTV23SourceMarkedCut

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

theorem sourceWalk_backward_clean_cut {A : Type} [Fintype A] [DecidableEq A]
    (K e : ℕ) (mark : K∣e) (F R : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) (delta mu nu c : ℝ)
    (δ : 0≤delta) (hc : 0<c) (p : (ptWord (PPTChoi.choi R)).PosSemidef)
    (i j : W) (hi : e≤(sourceWalkSite i).val) (hj : (sourceWalkSite j).val<e) :
    (ptWord (PPTChoi.choi
      ((cleanUniformizedRate (sourceWalkRate delta mu nu) sourceWalkIsReset c i j:ℂ)•
         cleanUniformizedChannel (sourceWalkChannel K F R) i j))).PosSemidef := by
  have ne : i≠j := fun eq => by subst j; omega
  cases i with
  | inr i =>
    cases j <;> simp only [cleanUniformizedRate,sourceWalkIsReset,if_true,if_neg ne,
      add_zero,Complex.ofReal_zero,zero_smul,choi_linear_zero]
    all_goals exact (Matrix.PosSemidef.zero : (0:Matrix (A×A) (A×A) ℂ).PosSemidef)
  | inl i =>
    cases j with
    | inr j =>
      simp only [cleanUniformizedRate,sourceWalkIsReset,if_true,if_neg ne,
        add_zero,Complex.ofReal_zero,zero_smul,choi_linear_zero]
      exact (Matrix.PosSemidef.zero : (0:Matrix (A×A) (A×A) ℂ).PosSemidef)
    | inl j =>
      change e ≤ i.val at hi
      change j.val<e at hj
      by_cases adj : sourcePathAdjacent i j
      · have step : j.val+1=i.val := by
          rcases adj with adj|adj
          · omega
          · exact adj
        have ee : i.val=e := by omega
        have f : sourceWalkChannel K F R (.inl i:W) (.inl j)=R :=
          sourceWalkChannel_backward K F R i j step (ee.symm ▸ mark)
        simp only [cleanUniformizedRate,sourceWalkIsReset,Bool.false_eq_true,if_false,if_neg ne,
          add_zero,sourceWalkRate,if_pos adj,cleanUniformizedChannel,f,choi_smul_linear,ptWord_smul]
        exact LeanSuite.GlueV10.real_smul_psd _ (div_nonneg δ hc.le) p
      · simp only [cleanUniformizedRate,sourceWalkIsReset,Bool.false_eq_true,if_false,if_neg ne,
          add_zero,sourceWalkRate,if_neg adj,zero_div,Complex.ofReal_zero,zero_smul,choi_linear_zero]
        exact (Matrix.PosSemidef.zero : (0:Matrix (A×A) (A×A) ℂ).PosSemidef)

#print axioms sourceWalk_backward_clean_cut
end
end LeanSuite.PPTSlot
