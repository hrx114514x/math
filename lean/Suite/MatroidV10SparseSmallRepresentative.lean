import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E G : Type} [DecidableEq E] [DecidableEq G]

/-- Elementary representative extraction for sufficiently few groups.
It does not use either topological theorem. -/
theorem sparse_small_family_representatives
    (groups : Finset G) (A : G → Finset E) (x : E → ℝ)
    (hx : ∀ e, 0≤x e) (B : ℝ) (hB : 0≤B)
    (valid : Finset E → Prop) (bad : Finset E → Finset E) (h0 : valid ∅)
    (hBad : ∀ S, valid S → rankLoad x (bad S) ≤ B*S.card)
    (hAdd : ∀ S e, valid S → e∉bad S → valid (insert e S))
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (hMass : ∀ j∈groups,B*((groups.card-1:ℕ):ℝ)<rankLoad x (A j)) :
    ∃ S : Finset E, valid S ∧ S⊆groups.biUnion A ∧ S.card=groups.card ∧
      ∀ j∈groups,(S∩A j).card=1 := by
  classical
  induction groups using Finset.induction_on with
  | empty => exact ⟨∅,h0,by simp,by simp,by simp⟩
  | @insert g groups hg ih =>
    have hSub : groups ⊆ insert g groups := Finset.subset_insert _ _
    obtain ⟨S,hS,hSsub,hScard,hSrep⟩ := ih
      (fun _ hi _ hj hd => hDis (hSub hi) (hSub hj) hd)
      (fun j hj => (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le_sub_right (Finset.card_le_card hSub) 1) hB).trans_lt
        (hMass j (hSub hj)))
    have hSL : Disjoint S (A g) := by
      refine Finset.disjoint_left.mpr (fun e he hge => ?_)
      obtain ⟨j,hj,hje⟩ := Finset.mem_biUnion.mp (hSsub he)
      exact (Finset.disjoint_left.mp (hDis (hSub hj) (Finset.mem_insert_self _ _)
        (fun h => hg (h ▸ hj)))) hje hge
    have hMass' : B*S.card<rankLoad x (A g) := by
      simpa [hScard,Finset.card_insert_of_not_mem hg] using hMass g (Finset.mem_insert_self g groups)
    have hExists : ∃ e ∈ A g,e∉bad S := by
      by_contra h
      push_neg at h
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (show A g⊆bad S from h) (fun e _ _ => hx e)
      exact (not_lt_of_ge (hle.trans (hBad S hS))) hMass'
    obtain ⟨e,he,heBad⟩ := hExists
    have hES : e∉S := fun h => (Finset.disjoint_left.mp hSL) h he
    refine ⟨insert e S,hAdd S e hS heBad,?_,by simp [Finset.card_insert_of_not_mem hES,
      Finset.card_insert_of_not_mem hg,hScard],?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_insert_self _ _,he⟩
      · obtain ⟨j,hj,hja⟩ := Finset.mem_biUnion.mp (hSsub ha)
        exact Finset.mem_biUnion.mpr ⟨j,hSub hj,hja⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have hEq : insert e S ∩ A j = {e} := by
          ext a
          simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          constructor
          · rintro ⟨rfl|ha,ha'⟩
            · rfl
            · exact False.elim ((Finset.disjoint_left.mp hSL) ha ha')
          · rintro rfl
            exact ⟨Or.inl rfl,he⟩
        simp [hEq]
      · have hjg : g≠j := fun h => hg (h.symm ▸ hj)
        have hEJ : e∉A j := fun h => (Finset.disjoint_left.mp
          (hDis (Finset.mem_insert_self _ _) (hSub hj) hjg)) he h
        have hEq : insert e S ∩ A j = S ∩ A j := by
          ext a
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl|ha,ha'⟩
            · exact False.elim (hEJ ha')
            · exact ⟨ha,ha'⟩
          · exact fun h => ⟨Or.inr h.1,h.2⟩
        simpa [hEq] using hSrep j hj

#print axioms sparse_small_family_representatives
end
end MatroidBounds
