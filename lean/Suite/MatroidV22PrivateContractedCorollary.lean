import Suite.MatroidV22PrivateAllNearCliques

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C G : Type} [Fintype E] [Fintype C] [Fintype G] [DecidableEq E] [DecidableEq C] [DecidableEq G]

/-- The near-clique result applies to any common contraction after
restriction to positive weights: a positive feasible weight rules out
loops in each contracted rank, so no additional geometric claim is used. -/
theorem private_near_cliques_positive_feasible_ranks
    (r : C → Finset E → ℕ)
    (hZero : ∀ c,r c ∅=0) (hCard : ∀ c S,r c S≤S.card)
    (hMono : ∀ c,∀ ⦃S T⦄,S⊆T → r c S≤r c T)
    (hSubmod : ∀ c S T,r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (A : G → Finset E) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) A)
    (x : E → ℝ) (hx : ∀ e,0<x e) (hFeas : ∀ c S,rankLoad x S≤r c S)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → a≠b → ∃ c,r c {a,b}≤1)
    (d : ℝ) (hd : 1≤d) (hC : (Fintype.card C:ℝ)=d+1)
    (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hW : ∀ g,rankLoad x (A g)=d-η g) :
    ∃ L : G → Finset E,
      (∀ g,L g⊆A g ∧
        rankLoad x (A g)-4*((d+1)/d)*(rankLoad x (A g)*η g+1)-12300≤rankLoad x (L g)) ∧
      ∀ choice : Finset E, (∀ e∈choice,∃ g,e∈L g) →
        (∀ g,(choice∩L g).card≤1) → ∀ c,r c choice=choice.card := by
  have hNonloop (c : C) (e : E) : r c {e}=1 := by
    have hlo : x e≤r c {e} := by simpa [rankLoad] using hFeas c {e}
    have hn : 0<r c {e} := by exact_mod_cast (hx e).trans_le hlo
    have hi : r c {e}≤1 := by simpa using hCard c {e}
    omega
  exact private_all_near_cliques_literal r ⟨hZero,hCard,hNonloop,hMono,hSubmod⟩
    A hDis x (fun e => (hx e).le) hFeas hMeet d hd hC η hη hW

#print axioms private_near_cliques_positive_feasible_ranks
end
end MatroidBounds
