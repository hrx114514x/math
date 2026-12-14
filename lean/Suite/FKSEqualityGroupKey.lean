import Suite.FKSEqualityAllPositiveGroups

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem saturated_group_intersect (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) (e f : E) (he : e∈S) (hf : f∈S) :
    (ed e ∩ ed f).Nonempty := by
  classical
  rcases hS with h₁|h₂
  · obtain ⟨v,hVal,_,_,_⟩ := h₁
    simp [hVal e he,hVal f hf]
  obtain ⟨k,⟨P,hK⟩,_,_,_⟩ := h₂
  let ie : ↥(S.image ed) := ⟨ed e,Finset.mem_image_of_mem ed he⟩
  let jf : ↥(S.image ed) := ⟨ed f,Finset.mem_image_of_mem ed hf⟩
  by_cases q : ed e=ed f
  · rw [← q,Finset.inter_self]
    apply Finset.card_pos.mp
    change 0 < ie.val.card
    rw [P.rank_exact ie]
    have HP := P.two_le
    omega
  · have hne : ie ≠ jf := fun h => q (congrArg Subtype.val h)
    have h := P.line_intersection ie jf hne
    change (ed e ∩ ed f).card=1 at h
    rw [← Finset.card_pos,h]
    decide

theorem saturated_group_isolated (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) (e : E) (he : e∈S)
    (f : E) (hf : f∉S) : Disjoint (ed e) (ed f) :=
  hS.elim (fun h => h.choose_spec.2.2.1 e he f hf)
    (fun h => h.choose_spec.2.2.1 e he f hf)

theorem saturated_group_price_eq (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) (e : E) (he : e∈S)
    (f : E) (hf : f∈S) : w e=w f :=
  hS.elim (fun h => h.choose_spec.2.2.2 e he f hf)
    (fun h => h.choose_spec.2.2.2 e he f hf)

theorem saturated_group_eq_neighborhood (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) (e : E) (he : e∈S) :
    closedNeighbors ed e=S := by
  ext g
  simp only [closedNeighbors,blockers,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hh
    by_contra hg
    exact hh (saturated_group_isolated ed x w S hS e he g hg)
  · intro hg
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (saturated_group_intersect ed x w S hS e g he hg)

theorem saturated_group_finite_matching_cap (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) (m : Finset E) (hm : Matching ed m) :
    (m∩S).card≤1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hn
  obtain ⟨heM,heS⟩ := Finset.mem_inter.mp he
  obtain ⟨hfM,hfS⟩ := Finset.mem_inter.mp hf
  exact (Finset.not_disjoint_iff_nonempty_inter.mpr (saturated_group_intersect ed x w S hS e f heS hfS))
    (hm e heM f hfM hn)

theorem saturated_group_reprice (ed : E → Finset V) (x w : E → ℝ)
    (S : Finset E) (hS : IsSaturatedGroup ed x w S) :
    IsSaturatedGroup ed x (fun _ => 0) S := by
  rcases hS with h1|h2
  · obtain ⟨v,hE,hL,hI,_⟩ := h1
    exact Or.inl ⟨v,hE,hL,hI,fun _ _ _ _ => rfl⟩
  · obtain ⟨k,hE,hL,hI,_⟩ := h2
    exact Or.inr ⟨k,hE,hL,hI,fun _ _ _ _ => rfl⟩

#print axioms saturated_group_eq_neighborhood
#print axioms saturated_group_finite_matching_cap
end
end FKS
