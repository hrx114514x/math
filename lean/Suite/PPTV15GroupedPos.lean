import Suite.PPTV15GroupedGram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L D : Type} [Fintype Q] [Fintype L] [Fintype D]
variable [DecidableEq Q] [DecidableEq L]
local notation "W" => D → ℂ
local notation "Z" => ((Q×L)×D) → ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem groupedGram_pos (K : Q → L → Submodule ℂ W) : (groupedGram K).PosSemidef := by
  constructor
  · ext ⟨⟨q,p⟩,d⟩ ⟨⟨q',p'⟩,d'⟩
    by_cases h : q=q'
    · subst q'
      simpa [groupedGram,Matrix.conjTranspose_apply] using congrFun
        (congrFun (overlapGram_pos (K q)).isHermitian (p,d)) (p',d')
    · simp [groupedGram,Matrix.conjTranspose_apply,h,Ne.symm h]
  · intro z
    change 0 ≤ form (groupedGram K) z z
    have e : form (groupedGram K) z z =
        ∑ q, form (overlapGram (K q)) (fun b => z ((q,b.1),b.2))
          (fun b => z ((q,b.1),b.2)) := by
      simp only [LeanSuite.GlueV10.form,dotProduct,Pi.star_apply,Fintype.sum_prod_type]
      simp only [show ∀ (q : Q) (p : L) (d : D),
        (groupedGram K *ᵥ z) ((q,p),d) =
          (overlapGram (K q) *ᵥ (fun b => z ((q,b.1),b.2))) (p,d)
        from fun q p d => groupedGram_mulVec K z q (p,d)]
    rw [e]
    apply Finset.sum_nonneg
    intro q _
    exact (overlapGram_pos (K q)).2 _

#print axioms groupedGram_pos
end
end LeanSuite.PPTSlot
