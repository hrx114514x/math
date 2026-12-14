import Suite.PPTV15SimpleSpan

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => R→A
local notation "W" => D→ℂ
local notation "L" => Q×R×R×F×F

/-- Words whose distinguished factor is in the old Alice subspace
matching one of the *two exact labels* of the new diagonal block. -/
def ordinaryMarkedWords (α : A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ)) (p : L) : Set W :=
  {w | ∃ flag : Bool, ∃ a : R→A→ℂ, ∃ s : R,
      let r := if flag then p.2.1 else p.2.2.1
      let i := if flag then p.2.2.2.1 else p.2.2.2.2
      r≠s ∧ a r∈U p.1 r i ∧ (∀ j, j≠r → j≠s → a j=α) ∧ w=tensorProductVec a }

theorem fullTestSpace_le_ordinaryMarkedWords (α : A→ℂ) (S : Q→Finset R)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (p : L) :
    fullTestSpace α S U p ≤ Submodule.span ℂ (ordinaryMarkedWords α U p) := by
  classical
  unfold fullTestSpace
  split_ifs with hs
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro w (h|h)
      · obtain ⟨v,hv,rfl⟩ := h
        apply Submodule.subset_span
        refine ⟨true,Function.update (fun _ => α) p.2.1 v,p.2.2.1,hs.2.2,?_,?_,rfl⟩
        · simpa using hv
        · intro j hj _
          simp only [if_true, Bool.false_eq_true, if_false] at hj
          simpa [Function.update_of_ne hj]
      · obtain ⟨v,hv,t,b,hne,rfl⟩ := h
        apply Submodule.subset_span
        refine ⟨true,Function.update (Function.update (fun _ => α) p.2.1 v) t b,t,hne,?_,?_,rfl⟩
        · simpa [Function.update_of_ne hne] using hv
        · intro j hj ht
          simp only [if_true, Bool.false_eq_true, if_false] at hj
          simpa [Function.update_of_ne ht,Function.update_of_ne hj]
    · apply Submodule.span_le.mpr
      rintro w (h|h)
      · obtain ⟨v,hv,rfl⟩ := h
        apply Submodule.subset_span
        refine ⟨false,Function.update (fun _ => α) p.2.2.1 v,p.2.1,Ne.symm hs.2.2,?_,?_,rfl⟩
        · simpa using hv
        · intro j hj _
          simp only [if_true, Bool.false_eq_true, if_false] at hj
          simpa [Function.update_of_ne hj]
      · obtain ⟨v,hv,t,b,hne,rfl⟩ := h
        apply Submodule.subset_span
        refine ⟨false,Function.update (Function.update (fun _ => α) p.2.2.1 v) t b,t,hne,?_,?_,rfl⟩
        · simpa [Function.update_of_ne hne] using hv
        · intro j hj ht
          simp only [if_true, Bool.false_eq_true, if_false] at hj
          simpa [Function.update_of_ne ht,Function.update_of_ne hj]
  · exact bot_le

theorem ordinary_marked_finite_generator (α : A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ)) (p : L) :
    let I := Fin (Module.finrank ℂ (Submodule.span ℂ (ordinaryMarkedWords α U p)))
    ∃ f : I→W, (∀ i,f i∈ordinaryMarkedWords α U p) ∧
      ∀ w∈Submodule.span ℂ (ordinaryMarkedWords α U p), ∃ c : I→ℂ, ∑ i,c i•f i=w := by
  obtain ⟨f,h,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (ordinaryMarkedWords α U p)
  exact ⟨f,h,fun w hw => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rwa [hspan])⟩

#print axioms fullTestSpace_le_ordinaryMarkedWords
#print axioms ordinary_marked_finite_generator
end
end LeanSuite.PPTSlot
