import Suite.MatroidV22PrivateResidualGroupRepresentatives
import Suite.MatroidV10SparseInsertionClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

/-- Contract the selected labels in the original direct sum, not an
unrelated reduced rank. The new color rank decomposes exactly into the
literal contractions of its summand traces. -/
theorem sparse_contract_direct_sum_exact
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (J : Finset E) (c : C) (S : Finset E) :
    finiteContractRank (R c) J S=
      ∑ b : B,finiteContractRank (loc (c,b)) (J.filter (fun e => part c e=b))
        (S.filter (fun e => part c e=b)) := by
  classical
  unfold finiteContractRank
  rw [hR c (S∪J),hR c J]
  have hFilter (b : B) : (S∪J).filter (fun e => part c e=b)=
      S.filter (fun e => part c e=b)∪J.filter (fun e => part c e=b) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  have hh : (∑ b : B,((loc (c,b) (S.filter (fun e => part c e=b)∪J.filter (fun e => part c e=b))-
      loc (c,b) (J.filter (fun e => part c e=b)))+loc (c,b) (J.filter (fun e => part c e=b)))) =
      ∑ b : B,loc (c,b) ((S∪J).filter (fun e => part c e=b)) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hFilter,Nat.sub_add_cancel (hm (c,b) Finset.subset_union_right)]
  rw [Finset.sum_add_distrib] at hh
  omega

/-- Local rank-one status stays rank at most one under actual
contraction; the contracted rank is also a cardinal-bounded monotone
submodular rank on all traces. -/
theorem sparse_contracted_component_rank_axioms
    (loc : C×B→Finset E→ℕ)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (J : C×B→Finset E)
    (ordinary : C×B→Prop) (part : C→E→B)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1) :
    let rank (p : C×B) := finiteContractRank (loc p) (J p)
    (∀ p,rank p ∅=0) ∧ (∀ p,∀ ⦃A B⦄,A⊆B → rank p A≤rank p B) ∧
      (∀ p A B,rank p (A∪B)+rank p (A∩B)≤rank p A+rank p B) ∧
      (∀ p A,rank p A≤A.card) ∧
      ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → rank (c,b) S≤1 := by
  dsimp only
  have hB (p : C×B) (S : Finset E) : finiteContractRank (loc p) (J p) S≤loc p S := by
    have hh := hs p S (J p)
    unfold finiteContractRank
    omega
  exact ⟨fun p => (finite_contract_submod (loc p) (hm p) (hs p) (J p)).1,
    fun p _ _ h => Nat.sub_le_sub_right (hm p (Finset.union_subset_union h Finset.Subset.rfl)) _,
    fun p => (finite_contract_submod (loc p) (hm p) (hs p) (J p)).2,
    fun p A => (hB p A).trans (hc p A),
    fun c b h S hS => (hB _ S).trans (hOrd c b h S hS)⟩

#print axioms sparse_contract_direct_sum_exact
#print axioms sparse_contracted_component_rank_axioms
end
end MatroidBounds
