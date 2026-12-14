import Suite.MatroidV22SparseContractDirectSum
import Suite.MatroidV10SparseResidualActual

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- Genuine slots in different direct summands cannot meet after any
common contraction, provided each is still a nonloop. -/
theorem sparse_rainbow_distinct_parts_after_contraction
    (r : C→Finset E→ℕ) (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (c : C) (P : Finset E) (a b : E) (h : part c a≠part c b)
    (ha : finiteContractRank (r c) P {a}=1)
    (hb : finiteContractRank (r c) P {b}=1) :
    finiteContractRank (r c) P {a,b}=2 := by
  classical
  have hA (j : B) : ({a}:Finset E).filter (fun e => part c e=j)=if part c a=j then {a} else ∅ := by
    by_cases h' : part c a=j <;> ext e <;> simp_all [Finset.mem_filter]
  have hB (j : B) : ({b}:Finset E).filter (fun e => part c e=j)=if part c b=j then {b} else ∅ := by
    by_cases h' : part c b=j <;> ext e <;> simp_all [Finset.mem_filter]
  have hSum := sparse_contract_direct_sum_exact part loc r hR hm P c ({a,b}:Finset E)
  have hs (u : E) := sparse_contract_direct_sum_exact part loc r hR hm P c {u}
  rw [hs a] at ha
  rw [hs b] at hb
  rw [hSum]
  have hT :
      (∑ j : B,finiteContractRank (loc (c,j)) (P.filter (fun e => part c e=j))
        (({a,b}:Finset E).filter (fun e => part c e=j)))=
      (∑ j : B,finiteContractRank (loc (c,j)) (P.filter (fun e => part c e=j))
        (({a}:Finset E).filter (fun e => part c e=j)))+
      (∑ j : B,finiteContractRank (loc (c,j)) (P.filter (fun e => part c e=j))
        (({b}:Finset E).filter (fun e => part c e=j))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he : ({a,b}:Finset E) = {a}∪{b} := by ext e; simp
    rw [he]
    have hF : (({a}:Finset E)∪{b}).filter (fun e => part c e=j)=
        ({a}:Finset E).filter (fun e => part c e=j) ∪ ({b}:Finset E).filter (fun e => part c e=j) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_union]; tauto
    rw [hF,hA,hB]
    by_cases h₁ : part c a=j <;> by_cases h₂ : part c b=j
    · exact (h (h₁.trans h₂.symm)).elim
    · simp [h₁,h₂,finiteContractRank]
    · simp [h₁,h₂,finiteContractRank]
    · simp [h₁,h₂,finiteContractRank]
  rw [hT,ha,hb]

/-- An originally selected-set free candidate cannot meet the residual
parallel slot of a blocked label in that color. -/
theorem sparse_rainbow_blocked_free_distinct_residual
    (r : Finset E→ℕ)
    (hm : ∀ ⦃S T⦄,S⊆T → r S≤r T)
    (hs : ∀ S T,r (S∪T)+r (S∩T)≤r S+r T)
    (P S : Finset E) (hPS : P⊆S) (a b : E)
    (hb : b∈actualRankClosure r S) (ha : a∉actualRankClosure r S)
    (hbP : finiteContractRank r P {b}=1) :
    ¬finiteContractRank r P {a,b}≤1 := by
  classical
  intro hh
  have hB : r (insert b P)=r P+1 := by
    unfold finiteContractRank at hbP
    rw [show ({b}:Finset E)∪P=insert b P by ext a; simp] at hbP
    omega
  have hEq₀ : ({a,b}:Finset E)∪P=insert a (insert b P) := by ext v; simp [or_assoc]
  unfold finiteContractRank at hh
  rw [hEq₀] at hh
  have hSub : insert b P⊆insert a (insert b P) := Finset.subset_insert _ _
  have hEq : r (insert a (insert b P))=r (insert b P) := by
    have hvar := hm hSub
    omega
  have h := rank_union_closure_eq r hm hs (insert b P) (insert a (insert b P)) S hSub hEq
  have hBase : insert b P∪S=insert b S := by
    ext v
    simp only [Finset.mem_union,Finset.mem_insert]
    exact ⟨fun hv => hv.elim (fun h => h.elim Or.inl (fun h => Or.inr (hPS h))) Or.inr,
      fun hv => hv.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
  have hNew : insert a (insert b P)∪S=insert a (insert b S) := by
    rw [Finset.insert_union,hBase]
  rw [hNew,hBase] at h
  have hb' := (Finset.mem_filter.mp hb).2
  have hA' : r (insert a S)≤r (insert a (insert b S)) :=
    hm (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  apply ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (hA'.trans_eq (h.trans hb'))
    (hm (Finset.subset_insert _ _))⟩

#print axioms sparse_rainbow_distinct_parts_after_contraction
#print axioms sparse_rainbow_blocked_free_distinct_residual
end
end MatroidBounds
