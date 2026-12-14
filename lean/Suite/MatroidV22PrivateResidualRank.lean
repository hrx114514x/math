import Suite.MatroidV22PrivateRecontraction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

def privateResidualRank
    (r : C → Finset E → ℕ) (rep : C → V → E) (J : Finset E) (c : C) (A : Finset V) : ℕ :=
  finiteContractRank (r c) J (A.image (rep c))

/-- Rank axioms allowing newly formed loops and parallel representatives.
This is the exact residual rank on fixed original representatives. -/
theorem private_residual_rank_weak_axioms
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (J : Finset E) (c : C) :
    let f := privateResidualRank r rep J c
    f ∅=0 ∧ (∀ A,f A≤A.card) ∧ (∀ ⦃A B⦄,A⊆B → f A≤f B) ∧
      ∀ A B,f (A∪B)+f (A∩B)≤f A+f B := by
  classical
  let f := privateResidualRank r rep J c
  have h0 : f ∅=0 := by simp [f,privateResidualRank,finiteContractRank]
  have hC (A : Finset V) : f A≤A.card := by
    have hs := hr.submod c (A.image (rep c)) J
    have hc := (hr.cardLe c (A.image (rep c))).trans Finset.card_image_le
    unfold f privateResidualRank finiteContractRank
    omega
  have hM {A B : Finset V} (h : A⊆B) : f A≤f B :=
    Nat.sub_le_sub_right (hr.mono c (Finset.union_subset_union (Finset.image_subset_image h) Finset.Subset.rfl)) _
  refine ⟨h0,hC,fun _ _ h => hM h,?_⟩
  intro A B
  have hh := (finite_contract_submod (r c) (hr.mono c) (hr.submod c) J).2
    (A.image (rep c)) (B.image (rep c))
  rw [← Finset.image_union] at hh
  have hAB : (A∩B).image (rep c)⊆A.image (rep c)∩B.image (rep c) := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).1,
      Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).2⟩
  exact (Nat.add_le_add_left (Nat.sub_le_sub_right
    (hr.mono c (Finset.union_subset_union hAB Finset.Subset.rfl)) _) _).trans hh

theorem private_residual_direct_rank_weak_axioms
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (J : Finset E) (color : V → C) :
    let F (A : Finset V) := ∑ c,privateResidualRank r rep J c (A.filter (fun v => color v=c))
    F ∅=0 ∧ (∀ A,F A≤A.card) ∧ (∀ ⦃A B⦄,A⊆B → F A≤F B) ∧
      ∀ A B,F (A∪B)+F (A∩B)≤F A+F B := by
  classical
  let f (c : C) := privateResidualRank r rep J c
  have hF := fun c => private_residual_rank_weak_axioms r hr rep J c
  refine ⟨?_,?_,?_,?_⟩
  · simp [(hF _).1]
  · intro A
    apply (Finset.sum_le_sum (fun c _ => (hF c).2.1 _)).trans
    simpa using (Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset C) color).le
  · intro A B h
    exact Finset.sum_le_sum (fun c _ => (hF c).2.2.1 (Finset.filter_subset_filter _ h))
  · intro A B
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    have hu : (A∪B).filter (fun v => color v=c) =
        A.filter (fun v => color v=c)∪B.filter (fun v => color v=c) := by
      ext v; simp only [Finset.mem_union,Finset.mem_filter]; tauto
    have hi : (A∩B).filter (fun v => color v=c) =
        A.filter (fun v => color v=c)∩B.filter (fun v => color v=c) := by
      ext v; simp only [Finset.mem_inter,Finset.mem_filter]; tauto
    rw [hu,hi]
    exact (hF c).2.2.2 _ _

#print axioms private_residual_rank_weak_axioms
#print axioms private_residual_direct_rank_weak_axioms
end
end MatroidBounds
