import Suite.MatroidV22SparseLiteralSlackIdentity
import Suite.MatroidV22RainbowExcludedColors
import Suite.MatroidV22SparsePrivatePivotRelease

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_rainbow_anchor_original_release_and_owner
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (S P : Finset E) (hS : commonRankIndependent r S) (hPS : P⊆S)
    (f a : E) (hf : f∈S\P) (j : C)
    (hOrd : sparseActualOrdinary part loc (j,part j f))
    (hEq : part j a=part j f)
    (hFree : ∀ c,c≠j → a∉actualRankClosure (r c) S) :
    (∀ c,finiteContractRank (r c) P {a}=1) ∧
    (∀ g∈S\P,∀ c,finiteContractRank (r c) P {a,g}≤1 → g=f) := by
  classical
  let ord := sparseActualOrdinary part loc
  have hOrd' (c : C) (b : B) (ho : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans ho
  have hFree' (c : C) (hc : c≠j) : finiteContractRank (r c) S {a}=1 := by
    unfold finiteContractRank
    rw [show ({a}:Finset E)∪S=insert a S by ext e; simp [or_comm]]
    have hNe : r c (insert a S)≠r c S := fun h =>
      hFree c hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hLo := hr.mono c (Finset.subset_insert a S)
    have hHi := hr.step c S a
    omega
  have hErase := sparse_remove_private_ordinary_pivot r hr part loc hR h0 ord hOrd'
    S hS f a (Finset.mem_sdiff.mp hf).1 j hEq (hEq.symm ▸ hOrd) hFree'
  have hP' : P⊆S.erase f := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hf).2 (h ▸ he),hPS he⟩
  have hA (c : C) : finiteContractRank (r c) P {a}=1 := by
    have h := finite_contract_rank_antitone (r c) (hr.mono c) (hr.submod c) P (S.erase f) hP' {a}
    rw [hErase c] at h
    unfold finiteContractRank at h ⊢
    rw [show ({a}:Finset E)∪P=insert a P by ext e; simp [or_comm]] at h ⊢
    have hh := hr.step c P a
    omega
  refine ⟨hA,?_⟩
  intro g hg c hcontact
  have hNon (c : C) : finiteContractRank (r c) P {g}=1 := by
    have hp := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hPS (hS c)
    have hSub : insert g P⊆S := Finset.insert_subset (Finset.mem_sdiff.mp hg).1 hPS
    have hi := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S (insert g P) hSub (hS c)
    unfold finiteContractRank
    rw [show ({g}:Finset E)∪P=insert g P by ext e; simp [or_comm],hi,hp,
      Finset.card_insert_of_not_mem (Finset.mem_sdiff.mp hg).2]
    omega
  have hc : c=j := by
    apply Classical.byContradiction
    intro hne
    have hBlock : g∈actualRankClosure (r c) S :=
      subset_actualRankClosure (r c) S (Finset.mem_sdiff.mp hg).1
    exact sparse_rainbow_blocked_free_distinct_residual (r c) (hr.mono c) (hr.submod c)
      P S hPS a g hBlock (hFree c hne) (hNon c) hcontact
  subst c
  have hpart : part j a=part j g :=
    sparse_parallel_contracted_same_summand r hr part loc hR hm P j a g (hA j) (hNon j) hcontact
  have hO : ord (j,part j g) := hpart ▸ (hEq.symm ▸ hOrd)
  exact sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd' S hS j g f
    (Finset.mem_sdiff.mp hg).1 (Finset.mem_sdiff.mp hf).1 a
    ((sparse_mem_ordinary_fiber part ord j a g).mpr ⟨hO,hpart⟩)
    ((sparse_mem_ordinary_fiber part ord j a f).mpr ⟨hOrd,hEq⟩)

#print axioms sparse_rainbow_anchor_original_release_and_owner
end
end MatroidBounds
