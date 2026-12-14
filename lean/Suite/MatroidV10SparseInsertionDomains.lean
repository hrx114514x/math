import Suite.MatroidV10SparseInsertionClip
open scoped BigOperators
namespace MatroidBounds
section
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- Proper domains may overlap. Reclip only an incident summand's
coordinates and merge the local corrections into one common vector. -/
theorem sparse_insertion_actual_domains
    (T : Finset I) (r : I → Finset E → ℕ) (J L dom : I → Finset E)
    (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A,r i A≤A.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (hFeas : ∀ i, ∀ A⊆dom i,rankLoad x A≤finiteContractRank (r i) (J i) A) :
    ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ i∈T, ∀ A⊆dom i,rankLoad z A≤finiteContractRank (r i) (J i∪L i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤∑ i ∈ T, ((L i).card:ℝ) := by
  classical
  have hClip (i : I) : ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ A⊆dom i,rankLoad z A≤finiteContractRank (r i) (J i∪L i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤(L i).card := by
    let w (e : E) := if e∈dom i then x e else 0
    have hwLoad (A : Finset E) : rankLoad w A = rankLoad x (A∩dom i) := by
      unfold rankLoad
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    have hwFeas (A : Finset E) : rankLoad w A≤finiteContractRank (r i) (J i) A := by
      rw [hwLoad]
      have hR : finiteContractRank (r i) (J i) (A∩dom i)≤finiteContractRank (r i) (J i) A :=
        Nat.sub_le_sub_right (hm i (Finset.union_subset_union Finset.inter_subset_left Finset.Subset.rfl)) _
      exact (hFeas i _ Finset.inter_subset_right).trans (by exact_mod_cast hR)
    obtain ⟨v,hv,hRank,hLoss⟩ := sparse_insertion_actual_rank_clipping
      (Finset.univ : Finset Unit) (fun _ => r i) (fun _ => J i) (fun _ => L i)
      (fun _ => hm i) (fun _ => hs i) (fun _ => hc i) w
      (fun e => by dsimp [w]; split <;> simp_all) (fun _ => hwFeas)
    let z (e : E) := if e∈dom i then v e else x e
    refine ⟨z,?_,?_,?_⟩
    · intro e
      by_cases he : e∈dom i
      · simpa [z,w,he] using hv e
      · simp [z,he,hx]
    · intro A ha
      have hEq : rankLoad z A=rankLoad v A :=
        Finset.sum_congr rfl (fun e he => by simp [z,ha he])
      rw [hEq]
      exact hRank () (Finset.mem_univ _) A
    · have hEq : rankLoad x Finset.univ-rankLoad z Finset.univ =
          rankLoad w Finset.univ-rankLoad v Finset.univ := by
        unfold rankLoad
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e∈dom i
        · simp [z,w,he]
        · have hzero : v e=0 := le_antisymm (by simpa [w,he] using (hv e).2) (hv e).1
          simp [z,w,he,hzero]
      rw [hEq]
      simpa using hLoss
  choose y hy using hClip
  obtain ⟨z,hz,hDown,_,hCost⟩ := merge_rank_clips_exact_loss T x hx y (fun i _ => (hy i).1)
  refine ⟨z,hz,?_,hCost.trans (Finset.sum_le_sum (fun i _ => (hy i).2.2))⟩
  intro i hi A ha
  exact (Finset.sum_le_sum (fun e _ => hDown i hi e)).trans ((hy i).2.1 A ha)

#print axioms sparse_insertion_actual_domains
end
end MatroidBounds
