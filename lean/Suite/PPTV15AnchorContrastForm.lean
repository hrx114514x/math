import Suite.PPTV15NearEstimates

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q H B : Type} [Fintype Q] [Fintype H] [Fintype B] [DecidableEq Q] [DecidableEq H]
local notation "form" => LeanSuite.GlueV10.form

def groupedAnchor (q : Q) : Q×H→ℂ := fun p => if p.1=q then 1 else 0

theorem grouped_anchor_marginal_form (X : Matrix ((Q×H)×B) ((Q×H)×B) ℂ) (q q' : Q) :
    form (bobMarginal X) (groupedAnchor q) (groupedAnchor q') = (collapseTest X q q').trace := by
  classical
  simp only [LeanSuite.GlueV10.form,dotProduct,Matrix.mulVec,Pi.star_apply,groupedAnchor,bobMarginal,
    Matrix.of_apply,Fintype.sum_prod_type,collapseTest,Matrix.trace,Matrix.diag_apply]
  rw [Finset.sum_eq_single q]
  · simp only [if_true,star_one,one_mul]
    have e (h : H) :
        (∑ a : Q, ∑ h' : H, (∑ b : B, X ((q,h),b) ((a,h'),b)) * (if a=q' then 1 else 0))
        = ∑ h' : H, ∑ b : B, X ((q,h),b) ((q',h'),b) := by
      rw [Finset.sum_eq_single q']
      · simp
      · intro z _ hz
        simp [hz]
      · simp
    simp_rw [e]
    calc
      _ = ∑ h : H, ∑ b : B, ∑ h' : H, X ((q,h),b) ((q',h'),b) := by
        apply Finset.sum_congr rfl
        intro h _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  · intro a _ h
    simp [h]
  · simp

/-- The actual difference of the two test anchors has precisely the
source contrast trace as its squared marginal seminorm. -/
theorem grouped_anchor_contrast_form (X : Matrix ((Q×H)×B) ((Q×H)×B) ℂ) (q q' : Q) :
    form (bobMarginal X) (groupedAnchor q-groupedAnchor q') (groupedAnchor q-groupedAnchor q') =
      (collapseTest X q q+collapseTest X q' q'-collapseTest X q q'-collapseTest X q' q).trace := by
  simp only [LeanSuite.GlueV10.form_subR,LeanSuite.GlueV10.form_subL,
    grouped_anchor_marginal_form,Matrix.trace_sub,Matrix.trace_add]
  ring

#print axioms grouped_anchor_marginal_form
#print axioms grouped_anchor_contrast_form
end
end LeanSuite.PPTSlot
