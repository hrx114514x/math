import Suite.MatroidV10PairExchange
import Suite.MatroidClosureBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E C : Type} [DecidableEq E] [Fintype E]

def actualRankClosure (r : Finset E → ℕ) (S : Finset E) : Finset E :=
  Finset.univ.filter (fun e => r (insert e S) = r S)

theorem subset_actualRankClosure (r : Finset E → ℕ) (S : Finset E) :
    S ⊆ actualRankClosure r S := by
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,by rw [Finset.insert_eq_of_mem he]⟩

/-- The literal rank-test closure has the same rank as its base. -/
theorem actualRankClosure_rank (r : Finset E → ℕ)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S : Finset E) : r (actualRankClosure r S) = r S := by
  classical
  have hAux (F : Finset E) (hF : ∀ e ∈ F, r (insert e S) = r S) : r (S ∪ F) ≤ r S := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F _ ih =>
      have h := ih (fun a ha => hF a (Finset.mem_insert_of_mem ha))
      have he := hF e (Finset.mem_insert_self _ _)
      have hh := hs (S ∪ F) (insert e S)
      have hi : r S ≤ r ((S ∪ F) ∩ insert e S) := hm (fun a ha =>
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ha,Finset.mem_insert_of_mem ha⟩)
      have hu : (S ∪ F) ∪ insert e S = S ∪ insert e F := by
        ext a
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [hu] at hh
      omega
  have hs' := subset_actualRankClosure r S
  apply Nat.le_antisymm _ (hm hs')
  have hh := hAux (actualRankClosure r S) (fun _ h => (Finset.mem_filter.mp h).2)
  rwa [Finset.union_eq_right.mpr hs'] at hh

/-- Positive maximum-price common independence forces every omitted element
    to meet at least one actual closure. -/
theorem outside_hits_actualRankClosure
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hmono : ∀ c, ∀ ⦃X Y⦄, X ⊆ Y → r c X ≤ r c Y)
    (hcard : ∀ c X, r c X ≤ X.card)
    (S : Finset E) (hS : ∀ c, r c S = S.card) (f : E) (hf : f ∉ S)
    (hq : 0 < q f)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S) :
    ∃ c : C, f ∈ actualRankClosure (r c) S := by
  classical
  by_contra! h
  have hi (c : C) : r c (insert f S) = (insert f S).card := by
    have hh : r c (insert f S) ≠ r c S := fun h' => h c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    have hle := hmono c (Finset.subset_insert f S)
    have hg := hcard c (insert f S)
    rw [hS c] at hh hle
    rw [Finset.card_insert_of_not_mem hf] at hg ⊢
    omega
  have hh := hopt (insert f S) hi
  unfold rankLoad at hh
  rw [Finset.sum_insert hf] at hh
  linarith

#print axioms actualRankClosure_rank
#print axioms outside_hits_actualRankClosure
end
end MatroidBounds
