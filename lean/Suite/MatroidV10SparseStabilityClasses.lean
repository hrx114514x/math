import Suite.MatroidV10SparseStabilityBasis
import Suite.MatroidV10ActualClosure
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- When a matroid has independent representatives of the remaining
parallel classes, every subset's actual rank counts its occupied slots. -/
theorem sparse_remaining_classes_are_partition_rank
    (r : Finset E → ℕ) (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (hc : ∀ A,r A≤A.card) (hStep : ∀ A e,r (insert e A)≤r A+1)
    (S : Finset E) (slot : E → V) (rep : V → E)
    (hInj : Set.InjOn rep (↑(S.image slot) : Set V))
    (hInd : r ((S.image slot).image rep)=((S.image slot).image rep).card)
    (hPar : ∀ e∈S, r {e}=1 ∧ r {rep (slot e)}=1 ∧ r {e,rep (slot e)}=1) :
    ∀ A⊆S,r A=(A.image slot).card := by
  classical
  have hGrow (a b : E) (T : Finset E) (hb : b∈T)
      (hPair : r {a,b}=r {b}) : a∈actualRankClosure r T := by
    have hEq (x : E) : ({a,b} : Finset E) ∪ T=insert a T := by
      ext e
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (h|rfl)|h <;> simp_all,
        fun h => by rcases h with h|h <;> simp_all⟩
    have hSub : ({b} : Finset E)⊆({a,b} : Finset E)∩T := by
      intro e he
      obtain rfl := Finset.mem_singleton.mp he
      simp [hb]
    have h := hs ({a,b} : Finset E) T
    rw [hEq a,hPair] at h
    have hLow := hm hSub
    have hMono := hm (Finset.subset_insert a T)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  intro A hA
  let B := (A.image slot).image rep
  have hB : B⊆(S.image slot).image rep :=
    Finset.image_subset_image (Finset.image_subset_image hA)
  have hBInd : r B=B.card := independent_rank_subsets r hc hStep _ _ hB hInd
  have hBC : B.card=(A.image slot).card := Finset.card_image_of_injOn
    (fun a ha b hb heq => hInj (Finset.image_subset_image hA ha) (Finset.image_subset_image hA hb) heq)
  have hAB : A⊆actualRankClosure r B := by
    intro e he
    have hr : rep (slot e)∈B := Finset.mem_image_of_mem rep (Finset.mem_image_of_mem slot he)
    have hp := hPar e (hA he)
    exact hGrow e (rep (slot e)) B hr (hp.2.2.trans hp.2.1.symm)
  have hBA : B⊆actualRankClosure r A := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    have hp := hPar e (hA he)
    exact hGrow (rep (slot e)) e A he (by simpa [Finset.pair_comm] using hp.2.2.trans hp.1.symm)
  have hRA := hm hAB
  have hRB := hm hBA
  rw [actualRankClosure_rank r hm hs] at hRA hRB
  exact (le_antisymm hRA hRB).trans (hBInd.trans hBC)

#print axioms sparse_remaining_classes_are_partition_rank
end
end MatroidBounds
