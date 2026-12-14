import Suite.MatroidV22SparseShrinkOriginal
import Suite.MatroidV10SparsePrivateContact

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

/-- Parallel nonloops of the contracted direct sum occupy one original
summand. The conclusion is valid without an independent base set. -/
theorem sparse_parallel_contracted_same_summand
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (P : Finset E) (c : C) (a b : E)
    (hA : finiteContractRank (R c) P {a}=1) (hB : finiteContractRank (R c) P {b}=1)
    (hPair : finiteContractRank (R c) P {a,b}≤1) : part c a=part c b := by
  classical
  let F := finiteContractRank (R c) P
  let L := fun j => finiteContractRank (loc (c,j)) (P.filter (fun e => part c e=j))
  have hSplit (S : Finset E) : F S=∑ j : B,L j (S.filter (fun e => part c e=j)) :=
    sparse_contract_direct_sum_exact part loc R hR hm P c S
  have hMono : F {b}≤F {a,b} := Nat.sub_le_sub_right
    (hr.mono c (Finset.union_subset_union (Finset.subset_insert a {b}) Finset.Subset.rfl)) _
  have hEq : F (insert a {b})=F {b} := by
    apply le_antisymm _ hMono
    exact hPair.trans (by exact hB.symm.le)
  apply Classical.byContradiction
  intro hne
  rw [hSplit,hSplit,direct_sum_insert_rank_eq_iff] at hEq
  have hFilter : ({b}:Finset E).filter (fun x => part c x=part c a)=∅ := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton,Finset.not_mem_empty,iff_false]
    rintro ⟨rfl,h⟩
    exact hne h.symm
  rw [hFilter,show insert a (∅:Finset E)={a} by simp] at hEq
  have hA' : L (part c a) {a}=1 :=
    (sparse_contracted_trace_rank part loc R hR hm P c (part c a) {a}
      (fun e he => by simp [Finset.mem_singleton.mp he])).symm.trans hA
  have h0 : L (part c a) ∅=0 := by simp [L,finiteContractRank]
  rw [hA',h0] at hEq
  omega

/-- Parallel nonloops transport upward in the contraction lattice as
long as the anchor remains a nonloop, with both endpoints retained. -/
theorem sparse_parallel_transport_larger_contraction
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (c : C)
    (P J : Finset E) (hJ : J⊆P) (e a : E)
    (he : finiteContractRank (r c) J {e}=1) (ha : finiteContractRank (r c) J {a}=1)
    (heP : finiteContractRank (r c) P {e}=1)
    (hPar : finiteContractRank (r c) J {e,a}≤1) :
    finiteContractRank (r c) P {a}=1 ∧ finiteContractRank (r c) P {e,a}≤1 := by
  let R := finiteContractRank (r c) J
  have hM : ∀ ⦃S T : Finset E⦄,S⊆T → R S≤R T :=
    fun _ _ h => Nat.sub_le_sub_right (hr.mono c (Finset.union_subset_union h Finset.Subset.rfl)) _
  have hS := (finite_contract_submod (r c) (hr.mono c) (hr.submod c) J).2
  have hR (T : Finset E) : finiteContractRank R P T=finiteContractRank (r c) P T := by
    unfold R
    rw [sparse_nested_contraction_rank (r c) (fun _ _ h => hr.mono c h),Finset.union_eq_right.mpr hJ]
  have hh := sparse_parallel_retained_rank R hM hS P e a he ha hPar ((hR {e}).trans heP)
  rwa [hR {a},hR {e,a}] at hh

theorem sparse_rank_load_retained_class
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (c : C) (P : Finset E)
    (z : E→ℝ) (hFeas : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S)
    (e : E) (he : finiteContractRank (r c) P {e}=1)
    (T : Finset E) (hT : ∀ a∈T,finiteContractRank (r c) P {a}=1 ∧
      finiteContractRank (r c) P {e,a}≤1) :
    rankLoad z T≤1 := by
  have hins : ∀ a : E,({a}:Finset E)∪P=insert a P := by intro a; ext f; simp
  have hPair (a : E) : ({e,a}:Finset E)∪P=insert a (insert e P) := by
    ext f; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
  have hA : r c (insert e P)=r c P+1 := by
    unfold finiteContractRank at he
    rw [hins] at he
    omega
  have hR := rank_of_one_contracted_slot (r c) P (hr.mono c) (hr.submod c) e hA T (by
    intro a ha
    have hh := (hT a ha).2
    unfold finiteContractRank at hh
    rw [hPair] at hh
    omega)
  have hC : finiteContractRank (r c) P T≤1 := by
    unfold finiteContractRank
    rw [Finset.union_comm]
    omega
  exact (hFeas c T (fun a ha => (hT a ha).1)).trans (by exact_mod_cast hC)

#print axioms sparse_parallel_contracted_same_summand
#print axioms sparse_parallel_transport_larger_contraction
#print axioms sparse_rank_load_retained_class
end
end MatroidBounds
