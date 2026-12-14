import Suite.MatroidV10SparseMergeClips
open scoped BigOperators
namespace MatroidBounds
section
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- Simultaneously reclip actual contracted ranks by the number of
prescribed labels in each summand, with one common residual vector. -/
theorem sparse_insertion_actual_rank_clipping
    (T : Finset I) (r : I → Finset E → ℕ) (J L : I → Finset E)
    (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A,r i A≤A.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (hFeas : ∀ i, ∀ A,rankLoad x A≤finiteContractRank (r i) (J i) A) :
    ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ i∈T, ∀ A,rankLoad z A≤finiteContractRank (r i) (J i∪L i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤∑ i ∈ T, ((L i).card:ℝ) := by
  classical
  have hClip (i : I) := by
    have hSub := finite_contract_submod (r i) (hm i) (hs i) (J i∪L i)
    apply downward_rank_clipping_exact_loss _ hSub.1 hSub.2 x hx ((L i).card:ℝ)
    intro A
    have hRank : finiteContractRank (r i) (J i) A ≤
        finiteContractRank (r i) (J i∪L i) A+(L i).card := by
      have h1 := hs i (J i) (L i)
      have h2 := hc i (L i)
      have h3 := hm i (show A∪J i⊆A∪(J i∪L i) from
        Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_left)
      unfold finiteContractRank
      omega
    have h : (finiteContractRank (r i) (J i) A:ℝ) ≤
        (finiteContractRank (r i) (J i∪L i) A:ℝ)+(L i).card := by exact_mod_cast hRank
    linarith only [h,hFeas i A]
  choose y hy using hClip
  obtain ⟨z,hz,hDown,_,hCost⟩ := merge_rank_clips_exact_loss T x hx y (fun i _ => (hy i).1)
  refine ⟨z,hz,?_,hCost.trans (Finset.sum_le_sum (fun i _ => (hy i).2.2))⟩
  intro i hi A
  exact (Finset.sum_le_sum (fun e _ => hDown i hi e)).trans ((hy i).2.1 A)

#print axioms sparse_insertion_actual_rank_clipping
end
end MatroidBounds
