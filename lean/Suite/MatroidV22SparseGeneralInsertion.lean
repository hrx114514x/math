import Suite.MatroidV22SparseRepresentativeGeneral
import Suite.MatroidV10SparseInsertionDomains
import Suite.MatroidV10SparseInsertionIncidence
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I] [DecidableEq G]

/-- Lemma 2 for arbitrary finite groups, following actual prescribed
exceptional contractions and simultaneous clipping of the candidate
weights, without a topological representative hypothesis. -/
theorem sparse_general_insertion_after_exceptional_contraction
    (groups : Finset G) (A : G → Finset E)
    (r : I → Finset E → ℕ) (J : I → Finset E) (L : Finset E)
    (dom : I → Finset E) (neighbor : E → Finset E)
    (hSym : ∀ e f,e∈neighbor f ↔ f∈neighbor e)
    (hm : ∀ i,∀ ⦃A B⦄,A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A,r i A≤A.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i B,B⊆dom i → rankLoad x B≤finiteContractRank (r i) (J i) B)
    (k : ℝ) (hk : 10^10≤k) (hL : L.card≤2)
    (hD : ∀ e,rankLoad x (neighbor e)≤9*(k/1000))
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤k/1000)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (hMass : ∀ g∈groups, k-8*(k/1000)-4*k/5≤rankLoad x (A g)) :
    ∃ S : Finset E, (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧
      (∀ i,finiteContractRank (r i) (J i∪(L∩dom i)) (S∩dom i)=(S∩dom i).card) ∧
      S⊆groups.biUnion A ∧ ∀ g∈groups,(S∩A g).card=1 := by
  classical
  let T := (Finset.univ : Finset I)
  let R (i : I) := finiteContractRank (r i) (J i∪(L∩dom i))
  obtain ⟨z,hz,hFeas',hCost⟩ := sparse_insertion_actual_domains T r J
    (fun i => L∩dom i) dom hm hs hc x (fun e => (hx e).1) hFeas
  have hk0 : (0:ℝ)≤k := by linarith
  have hInc := sparse_insertion_exception_count T L dom (k/1000) (by positivity) hL
    (fun e _ => hC e)
  have hBudget := hCost.trans hInc
  have hLoss (B : Finset E) : rankLoad x B-rankLoad z B≤2*(k/1000) := by
    unfold rankLoad at hBudget ⊢
    rw [← Finset.sum_sub_distrib] at hBudget ⊢
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun e _ _ => sub_nonneg.mpr (hz e).2)).trans hBudget
  have hR0 (i : I) : R i ∅=0 := (finite_contract_submod (r i) (hm i) (hs i) _).1
  have hRS (i : I) := (finite_contract_submod (r i) (hm i) (hs i) (J i∪(L∩dom i))).2
  have hRM (i : I) : ∀ ⦃A B : Finset E⦄, A⊆B → R i A≤R i B := fun _ _ h =>
    Nat.sub_le_sub_right (hm i (Finset.union_subset_union h Finset.Subset.rfl)) _
  have hFeasR (i : I) (B : Finset E) (hB : B⊆dom i) : rankLoad z B≤R i B :=
    hFeas' i (Finset.mem_univ _) B hB
  have hCard (i : I) (B : Finset E) : R i B≤B.card := by
    have hSub := hs i B (J i∪(L∩dom i))
    have h := hc i B
    unfold R finiteContractRank
    omega
  have hZ (e : E) : 0≤z e ∧ z e≤1 := ⟨(hz e).1,(hz e).2.trans (hx e).2⟩
  have hZD (e : E) : rankLoad z (neighbor e)≤9*(k/1000) :=
    (Finset.sum_le_sum (fun f _ => (hz f).2)).trans (hD e)
  have hAfter (g : G) (hg : g∈groups) : 2*(1+9*(k/1000)+k/1000)≤rankLoad z (A g) := by
    linarith only [hMass g hg,hLoss (A g),hk]
  obtain ⟨S,hS,hGraph,hRank,hCount⟩ := sparse_weighted_representatives_general groups A hDis
    neighbor hSym dom R hRM hRS hCard z hZ hFeasR (9*(k/1000)) (k/1000)
    (by positivity) (by positivity) hZD hC hAfter
  exact ⟨S,hGraph,hRank,hS,hCount⟩

#print axioms sparse_general_insertion_after_exceptional_contraction
end
end MatroidBounds
