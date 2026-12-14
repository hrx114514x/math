import Suite.PPTV15FullLabelSpaces
import Suite.PPTV15TwoSlotMarginal
import Suite.PPTV15ProjectionMarginalBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "W" => D→ℂ
local notation "L" => Q×R×R×F×F

def twoSlotWords (α : A→ℂ) : Set W :=
  { w | ∃ (v : R→A→ℂ) (S : Finset R), S.card≤2 ∧ (∀ r∉S, v r=α) ∧ w=tensorProductVec v }

theorem wordReplace_twoSlots (α v : A→ℂ) (r : R) :
    wordReplace α r v∈twoSlotWords α := by
  refine ⟨Function.update (fun _ => α) r v,{r},by simp,?_,rfl⟩
  intro t h
  exact Function.update_of_ne (by simpa using h) _ _

theorem wordDouble_twoSlots (α u v : A→ℂ) (r s : R) :
    wordDouble α r s u v∈twoSlotWords α := by
  refine ⟨Function.update (Function.update (fun _ => α) r u) s v,{r,s},?_,?_,rfl⟩
  · have hc := Finset.card_insert_le r ({s}:Finset R)
    simpa using hc
  · intro t h
    have h' : t≠r ∧ t≠s := by simpa using h
    rw [Function.update_of_ne h'.2,Function.update_of_ne h'.1]

theorem fullMarkedSpace_le_twoSlot (α : A→ℂ) (r : R) (U : Submodule ℂ (A→ℂ)) :
    fullMarkedSpace α r U≤Submodule.span ℂ (twoSlotWords α) := by
  apply Submodule.span_le.mpr
  rintro w (h|h)
  · obtain ⟨v,_,rfl⟩ := h
    exact Submodule.subset_span (wordReplace_twoSlots _ _ _)
  · obtain ⟨v,_,s,u,_,rfl⟩ := h
    exact Submodule.subset_span (wordDouble_twoSlots _ _ _ _ _)

theorem fullTestSpace_le_twoSlot (α : A→ℂ) (S : Q→Finset R)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (p : L) :
    fullTestSpace α S U p ≤ Submodule.span ℂ (twoSlotWords α) := by
  unfold fullTestSpace
  split_ifs
  · exact sup_le (fullMarkedSpace_le_twoSlot _ _ _) (fullMarkedSpace_le_twoSlot _ _ _)
  · exact bot_le

/-- The complete family of full label spaces and all columns in them
can be represented by one finite list of genuine words, each with at
most two exceptional slots. -/
theorem twoSlot_finite_generator (α : A→ℂ) :
    ∃ f : Fin (Module.finrank ℂ (Submodule.span ℂ (twoSlotWords (R:=R) α)))→W,
      (∀ i, f i∈twoSlotWords α) ∧ ∀ w∈Submodule.span ℂ (twoSlotWords α),
        ∃ c : Fin (Module.finrank ℂ (Submodule.span ℂ (twoSlotWords (R:=R) α)))→ℂ, ∑ i,c i • f i=w := by
  obtain ⟨f,h,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (twoSlotWords (R:=R) α)
  exact ⟨f,h,fun w hw => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rwa [hspan])⟩

#print axioms fullTestSpace_le_twoSlot
#print axioms twoSlot_finite_generator
end
end LeanSuite.PPTSlot
