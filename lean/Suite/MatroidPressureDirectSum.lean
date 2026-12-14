import Suite.MatroidPressureLocalMatroid
import Suite.MatroidPressureGlobal

namespace MatroidPressure
open scoped BigOperators
set_option maxRecDepth 10000

def ColorIndependent (i : Color) (s : Finset Elem) : Prop :=
  ∀ j : Block, BlockIndep (pressureRow i j) (s ∩ coloredBlock i j)

theorem restricted_partition (i : Color) (s : Finset Elem) :
    s = (Finset.univ : Finset Block).biUnion (fun j => s ∩ coloredBlock i j) := by
  ext e
  constructor
  · intro he
    obtain ⟨j,hj⟩ := color_cover i e
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j, Finset.mem_inter.mpr ⟨he,hj⟩⟩
  · intro he
    obtain ⟨_,_,hj⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp hj).1

theorem restricted_disjoint (i : Color) (s : Finset Elem) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset Block) : Set Block)
        (fun j => s ∩ coloredBlock i j) := by
  intro j _ k _ hne
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (color_pairwise_disjoint i j k hne)

theorem card_by_blocks (i : Color) (s : Finset Elem) :
    s.card = ∑ j : Block, (s ∩ coloredBlock i j).card := by
  conv_lhs => rw [restricted_partition i s, Finset.card_biUnion (restricted_disjoint i s)]

theorem color_indep_empty (i : Color) : ColorIndependent i ∅ := by
  intro j
  simpa only [Finset.empty_inter] using indep_empty (pressureRow i j)

theorem color_indep_subset (i : Color) {s t : Finset Elem} (hst : s ⊆ t)
    (ht : ColorIndependent i t) : ColorIndependent i s := by
  intro j
  exact indep_subset (pressureRow i j)
    (Finset.inter_subset_inter hst (Finset.Subset.refl _)) (ht j)

theorem color_indep_exchange (i : Color) {s t : Finset Elem}
    (hs : ColorIndependent i s) (ht : ColorIndependent i t) (hcard : s.card < t.card) :
    ∃ e ∈ t, e ∉ s ∧ ColorIndependent i (insert e s) := by
  have hex : ∃ j : Block, (s ∩ coloredBlock i j).card < (t ∩ coloredBlock i j).card := by
    by_contra! h
    have hh : (∑ j : Block, (t ∩ coloredBlock i j).card) ≤
        (∑ j : Block, (s ∩ coloredBlock i j).card) := Finset.sum_le_sum (fun j _ => h j)
    rw [← card_by_blocks i t, ← card_by_blocks i s] at hh
    exact (not_le_of_gt hcard) hh
  obtain ⟨j,hj⟩ := hex
  obtain ⟨e,he,hes,hn⟩ := indep_exchange (pressureRow i j) (hs j) (ht j) hj
  obtain ⟨het,hej⟩ := Finset.mem_inter.mp he
  refine ⟨e,het, fun hs' => hes (Finset.mem_inter.mpr ⟨hs',hej⟩), ?_⟩
  intro k
  by_cases hkj : k = j
  · subst k
    rw [Finset.insert_inter_of_mem hej]
    exact hn
  · have hk : e ∉ coloredBlock i k :=
      fun hk => (Finset.disjoint_left.mp (color_pairwise_disjoint i j k (Ne.symm hkj))) hej hk
    rw [Finset.insert_inter_of_not_mem hk]
    exact hs k

/-- The direct-sum color rank formula also is the genuine extremal
    independent-subset cardinality on the whole 769-element set. -/
theorem realizes_color_rank (i : Color) (s : Finset Elem) :
    (∀ t ⊆ s, ColorIndependent i t → t.card ≤ colorRank i s) ∧
      ∃ t ⊆ s, ColorIndependent i t ∧ t.card = colorRank i s := by
  classical
  constructor
  · intro t ht hI
    rw [card_by_blocks i t]
    apply Finset.sum_le_sum
    intro j _
    exact (realizes_local_rank (pressureRow i j) (s ∩ coloredBlock i j)
      Finset.inter_subset_right).1 _ (Finset.inter_subset_inter ht (Finset.Subset.refl _)) (hI j)
  · have hm (j : Block) :
        ∃ t ⊆ s ∩ coloredBlock i j, BlockIndep (pressureRow i j) t ∧
          t.card = localRank (pressureRow i j) (s ∩ coloredBlock i j) :=
        (realizes_local_rank (pressureRow i j) (s ∩ coloredBlock i j) Finset.inter_subset_right).2
    choose T hTsub hTind hTrank using hm
    let u := (Finset.univ : Finset Block).biUnion T
    have hlocal (j : Block) : u ∩ coloredBlock i j = T j := by
      ext e
      constructor
      · intro he
        obtain ⟨heu,hej⟩ := Finset.mem_inter.mp he
        obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp heu
        by_cases heq : k = j
        · simpa only [heq] using hk
        · exact False.elim ((Finset.disjoint_left.mp (color_pairwise_disjoint i k j heq))
            ((Finset.mem_inter.mp (hTsub k hk)).2) hej)
      · intro he
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,he⟩,
          (Finset.mem_inter.mp (hTsub j he)).2⟩
    refine ⟨u,?_ ,?_ ,?_⟩
    · intro e he
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_inter.mp (hTsub j hj)).1
    · intro j
      rw [hlocal]
      exact hTind j
    · rw [card_by_blocks i u]
      simp only [hlocal, hTrank, colorRank]

#print axioms color_indep_exchange
#print axioms realizes_color_rank
end MatroidPressure
