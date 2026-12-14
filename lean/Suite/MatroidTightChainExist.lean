import Suite.MatroidTightTrace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace MatroidBounds
open scoped BigOperators
variable {E : Type} [DecidableEq E] [Fintype E]

/-- The union of all tight sets is itself tight, exhibited without an
    appeal to any external choice of a maximal chain. -/
theorem top_tight_exists (x : E → ℝ) (r : Finset E → ℕ)
    (hzero : r ∅ = 0)
    (hfeas : ∀ A, rankLoad x A ≤ r A)
    (hsubmod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B) :
    ∃ T, Tight x r T ∧ ∀ A, Tight x r A → A ⊆ T := by
  classical
  let U := (Finset.univ : Finset E).powerset.filter (Tight x r)
  have he : Tight x r ∅ := by simp [Tight,rankLoad,hzero]
  have hU : U.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),he⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image U Finset.card hU
  have ht := (Finset.mem_filter.mp hT).2
  refine ⟨T,ht,?_⟩
  intro A hA e heA
  have hut : Tight x r (T ∪ A) := (tight_union_inter x r hfeas hsubmod T A ht hA).1
  have hu : T ∪ A ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hut⟩
  have hmax' := hmax _ hu
  have heq : T = T ∪ A := Finset.eq_of_subset_of_card_le Finset.subset_union_left hmax'
  rw [heq]
  exact Finset.mem_union_right _ heA

/-- Every strict tight interval has a next saturated step. Taking the
    minimum cardinality of a strictly larger tight set proves saturation. -/
theorem next_tight_exists (x : E → ℝ) (r : Finset E → ℕ)
    (A T : Finset E) (hAT : A ⊆ T) (hne : T ≠ A) (hT : Tight x r T) :
    ∃ B, Tight x r B ∧ A ⊆ B ∧ B ⊆ T ∧ B ≠ A ∧
      ∀ P, Tight x r P → A ⊆ P → P ⊆ B → P = A ∨ P = B := by
  classical
  let U := T.powerset.filter fun P => Tight x r P ∧ A ⊆ P ∧ P ≠ A
  have hUT : T ∈ U := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hT,hAT,hne⟩
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image U Finset.card ⟨T,hUT⟩
  obtain ⟨hBt,hB',hAB,hBA⟩ := Finset.mem_filter.mp hB
  have hBT := Finset.mem_powerset.mp hBt
  refine ⟨B,hB',hAB,hBT,hBA,?_⟩
  intro P hP hAP hPB
  by_cases heq : P = A
  · exact Or.inl heq
  · right
    have hPU : P ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hPB.trans hBT),hP,hAP,heq⟩
    exact Finset.eq_of_subset_of_card_le hPB (hmin _ hPU)

#print axioms top_tight_exists
#print axioms next_tight_exists
end MatroidBounds
