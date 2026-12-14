import Suite.MatroidExtreme

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0

def pressureRow (i : Color) (j : Block) : Row := ⟨129*i.val+j.val, by
  have hi := i.isLt
  have hj := j.isLt
  omega⟩

def coloredBlock (i : Color) (j : Block) : Finset Elem :=
  fullRow (pressureRow i j)

theorem mem_coloredBlock (i : Color) (j : Block) (e : Elem) :
    e ∈ coloredBlock i j ↔ e.val ∈ row i j := by
  unfold coloredBlock fullRow
  change e ∈ ((row i j).map (Fin.ofNat' 769)).toFinset ↔ _
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have hlt := (row_facts i j).2.1 a ha
    have h := congrArg Fin.val he
    change a % 769 = e.val at h
    rw [Nat.mod_eq_of_lt hlt] at h
    simpa only [h] using ha
  · intro he
    refine ⟨e.val,he, Fin.ext ?_⟩
    change e.val % 769 = e.val
    exact Nat.mod_eq_of_lt e.isLt

theorem color_pairwise_disjoint (i : Color) (j k : Block) (hne : j ≠ k) :
    Disjoint (coloredBlock i j) (coloredBlock i k) := by
  have h : ((List.finRange 129).flatMap (row i)).Nodup := by
    apply List.nodup_mergeSort.mp
    rw [color_partitions i]
    exact List.nodup_range
  have hd : (row i j).Disjoint (row i k) :=
    List.Pairwise.forall (fun _ _ hh => hh.symm) (List.nodup_flatMap.mp h).2
      (by simp) (by simp) hne
  exact Finset.disjoint_left.mpr fun e hj hk =>
    hd ((mem_coloredBlock i j e).mp hj) ((mem_coloredBlock i k e).mp hk)

theorem color_cover (i : Color) (e : Elem) : ∃ j : Block, e ∈ coloredBlock i j := by
  have hh : e.val ∈ List.range 769 := List.mem_range.mpr e.isLt
  rw [← color_partitions i] at hh
  have hm : e.val ∈ (List.finRange 129).flatMap (row i) :=
    (List.mergeSort_perm _ _).mem_iff.mp hh
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
  exact ⟨j,(mem_coloredBlock i j e).mpr hj⟩

theorem every_row (r : Row) : ∃ (i : Color) (j : Block), pressureRow i j = r := by
  refine ⟨⟨r.val / 129, ?_⟩, ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩, ?_⟩
  · have hr := r.isLt; omega
  · apply Fin.ext
    change 129*(r.val/129)+r.val%129 = r.val
    omega

def colorRank (i : Color) (s : Finset Elem) : ℕ :=
  ∑ j : Block, localRank (pressureRow i j) (s ∩ coloredBlock i j)

def InColorPolytope (a : Elem → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ ∀ (i : Color) (s : Finset Elem), (∑ e ∈ s, a e) ≤ colorRank i s

theorem block_polytope_iff_color (a : Elem → ℝ) :
    InRankPolytope a ↔ InColorPolytope a := by
  classical
  constructor
  · rintro ⟨hpos,hR⟩
    refine ⟨hpos,?_⟩
    intro i s
    have hU : s = (Finset.univ : Finset Block).biUnion (fun j => s ∩ coloredBlock i j) := by
      ext e
      constructor
      · intro he
        obtain ⟨j,hj⟩ := color_cover i e
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,Finset.mem_inter.mpr ⟨he,hj⟩⟩
      · intro he
        obtain ⟨_,_,hj⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_inter.mp hj).1
    have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset Block) : Set Block)
        (fun j => s ∩ coloredBlock i j) := by
      intro j _ k _ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (color_pairwise_disjoint i j k hne)
    calc
      _ = ∑ j : Block, ∑ e ∈ s ∩ coloredBlock i j, a e := by
        conv_lhs => rw [hU,Finset.sum_biUnion hdis]
      _ ≤ _ := by
        unfold colorRank
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum (fun j _ => hR _ _ Finset.inter_subset_right)
  · rintro ⟨hpos,hC⟩
    refine ⟨hpos,?_⟩
    intro r s hs
    obtain ⟨i,j,rfl⟩ := every_row r
    have he : colorRank i s = localRank (pressureRow i j) s := by
      unfold colorRank
      rw [Finset.sum_eq_single j]
      · have hs' : s ⊆ coloredBlock i j := hs
        rw [Finset.inter_eq_left.mpr hs']
      · intro k _ hkj
        have hdis : Disjoint s (coloredBlock i k) :=
          Disjoint.mono_left hs (color_pairwise_disjoint i j k hkj.symm)
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdis]
        simp [localRank]
      · simp
    simpa only [he] using hC i s

theorem xr_extreme_six_color (a b : Elem → ℝ) (ha : InColorPolytope a)
    (hb : InColorPolytope b) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hcombo : ∀ e, xr e = t * a e + (1-t) * b e) : a = xr ∧ b = xr :=
  xr_extreme_convex_combination a b ((block_polytope_iff_color a).mpr ha)
    ((block_polytope_iff_color b).mpr hb) t ht₀ ht₁ hcombo

theorem xr_in_six_color : InColorPolytope xr :=
  (block_polytope_iff_color xr).mp xr_in_polytope

#print axioms xr_extreme_six_color
end MatroidPressure
