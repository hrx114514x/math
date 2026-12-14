import Suite.MatroidV10PairExchange
import Suite.MatroidClosureBudget

namespace MatroidBounds
variable {E C : Type} [DecidableEq E]

theorem rank_le_rank_add_card_extra (r : Finset E → ℕ)
    (step : ∀ A a, r (insert a A) ≤ r A + 1) (A D : Finset E) :
    r (A ∪ D) ≤ r A + D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have hEq : A ∪ insert a D = insert a (A ∪ D) := by
      ext x
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    rw [hEq,Finset.card_insert_of_not_mem ha]
    have h := step (A ∪ D) a
    omega

theorem independent_rank_subsets (r : Finset E → ℕ)
    (hcard : ∀ A, r A ≤ A.card) (step : ∀ A a, r (insert a A) ≤ r A + 1)
    (S A : Finset E) (h : A ⊆ S) (hInd : r S = S.card) :
    r A = A.card := by
  have hA : A ∪ (S \ A) = S := by
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have he : e ∈ A → e ∈ S := fun he => h he
    tauto
  have hBound := rank_le_rank_add_card_extra r step A (S \ A)
  rw [hA,hInd,Finset.card_sdiff h] at hBound
  have hlo := Finset.card_le_card h
  have hhi := hcard A
  omega

/-- In a fixed color, two different selected elements cannot be parallel
    to the same nonloop. -/
theorem unique_selected_parallel_in_color
    (r : Finset E → ℕ)
    (hm : ∀ ⦃A B⦄, A ⊆ B → r A ≤ r B)
    (hs : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (hcard : ∀ A, r A ≤ A.card) (step : ∀ A a, r (insert a A) ≤ r A + 1)
    (S : Finset E) (hInd : r S = S.card)
    (f e g : E) (he : e ∈ S) (hg : g ∈ S) (hf : r {f} = 1)
    (hep : r {e} = 1) (hfe : r {f,e} ≤ 1) (hfg : r {f,g} ≤ 1) :
    e = g := by
  by_contra! hne
  have hPair : r {e,g} ≤ 1 := (parallel_insert_rank_eq r hm hs f e hf hep hfe {g}).symm.trans_le hfg
  have hSub : ({e,g} : Finset E) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact he
    · exact hg
  have hInd' := independent_rank_subsets r hcard step S {e,g} hSub hInd
  have hTwo : ({e,g} : Finset E).card = 2 := by simp [hne]
  omega

#print axioms independent_rank_subsets
#print axioms unique_selected_parallel_in_color
end MatroidBounds
