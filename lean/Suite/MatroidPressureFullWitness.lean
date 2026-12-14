import Suite.MatroidPressureDirectSum
import Suite.MatroidPressureProduct
import Suite.MatroidPressureRounding

namespace MatroidPressure
open scoped BigOperators
set_option maxRecDepth 10000

def CommonIndependent (s : Finset Elem) : Prop :=
  ∀ i : Color, ColorIndependent i s

theorem colorSet_common_independent (c : Nat) : CommonIndependent (colorSet c) := by
  intro i j
  exact ⟨Finset.inter_subset_right,
    (rank_eq_card_iff (pressureRow i j) _).mpr
      (Or.inl (color_block_small c (pressureRow i j)))⟩

def assembleColor (t : Block → Finset Elem) : Finset Elem :=
  (Finset.univ : Finset Block).biUnion t

theorem assemble_projection (i : Color) (t : Block → Finset Elem)
    (hs : ∀ j, t j ⊆ coloredBlock i j) (j : Block) :
    assembleColor t ∩ coloredBlock i j = t j := by
  ext e
  constructor
  · intro he
    obtain ⟨het,hej⟩ := Finset.mem_inter.mp he
    obtain ⟨k,_,hek⟩ := Finset.mem_biUnion.mp het
    by_cases hkj : k = j
    · simpa only [hkj] using hek
    · exact False.elim (Finset.disjoint_left.mp (color_pairwise_disjoint i k j hkj)
        (hs k hek) hej)
  · intro he
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,he⟩,hs j he⟩

theorem world_within_blocks (i : Color) (t : Block → Finset Elem)
    (ht : t ∈ BundleDomain i) (j : Block) :
    t j ⊆ coloredBlock i j := by
  change t ∈ Fintype.piFinset (fun j => (fullRow (bundleRow i j)).powerset) at ht
  simp only [Fintype.mem_piFinset, Finset.mem_powerset] at ht
  exact ht j

theorem bundle_assembled_independent (i : Color) (t : Block → Finset Elem)
    (ht : t ∈ BundleDomain i) (hp : 0 < BundleLaw i t) :
    ColorIndependent i (assembleColor t) := by
  intro j
  rw [assemble_projection i t (world_within_blocks i t ht) j]
  exact bundle_support i t ht hp j

theorem bundle_selected_equiv (i : Color) (t : Block → Finset Elem)
    (ht : t ∈ BundleDomain i) (j : Block) (e : Elem) (he : e ∈ coloredBlock i j) :
    e ∈ assembleColor t ↔ e ∈ t j := by
  rw [← assemble_projection i t (world_within_blocks i t ht) j]
  simp [Finset.mem_inter,he]

theorem bundle_closure_equiv (i : Color) (t : Block → Finset Elem)
    (ht : t ∈ BundleDomain i) (j : Block) (e : Elem) (he : e ∈ coloredBlock i j) :
    colorRank i (insert e (assembleColor t)) = colorRank i (assembleColor t)
      ↔ inClosure (bundleRow i j) (t j) e := by
  let g (k : Block) := localRank (pressureRow i k) (insert e (assembleColor t) ∩ coloredBlock i k)
  let f (k : Block) := localRank (pressureRow i k) (assembleColor t ∩ coloredBlock i k)
  change (∑ k : Block, g k) = (∑ k : Block, f k) ↔ _
  have ho : (∑ k ∈ (Finset.univ : Finset Block).erase j, g k) =
      ∑ k ∈ (Finset.univ : Finset Block).erase j, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hjk := Ne.symm (Finset.mem_erase.mp hk).1
    have hen : e ∉ coloredBlock i k :=
      fun hek => (Finset.disjoint_left.mp (color_pairwise_disjoint i j k hjk)) he hek
    simp [g,f,Finset.insert_inter_of_not_mem hen]
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ j),
    ← Finset.add_sum_erase _ f (Finset.mem_univ j), ho, add_right_cancel_iff]
  dsimp [g,f]
  rw [Finset.insert_inter_of_mem he, assemble_projection i t (world_within_blocks i t ht) j]
  rfl

/-- For each color, the quantified event is membership in its actual
    direct-sum matroid closure; the resulting scaled probabilities are exact. -/
theorem assembled_local_marginals (i : Color) (j : Block) (e : Elem)
    (he : e ∈ coloredBlock i j) :
    (∑ t ∈ (BundleDomain i).filter (fun t => e ∈ assembleColor t), BundleLaw i t) = x e/(501/100) ∧
    (501/100 : ℚ) *
      (∑ t ∈ (BundleDomain i).filter (fun t =>
          colorRank i (insert e (assembleColor t)) = colorRank i (assembleColor t)), BundleLaw i t) =
      (localPressure ⟨(bundleRow i j).val % 129, Nat.mod_lt _ (by decide)⟩ e.val : ℚ)/20 := by
  have h := (local_law (bundleRow i j)).2.2.2 e he
  have hselect : ((BundleDomain i).filter (fun t => e ∈ assembleColor t)) =
      (BundleDomain i).filter (fun t => e ∈ t j) := by
    ext t
    constructor <;> intro ht
    · obtain ⟨ht₀,ht₁⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht₀,(bundle_selected_equiv i t ht₀ j e he).mp ht₁⟩
    · obtain ⟨ht₀,ht₁⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht₀,(bundle_selected_equiv i t ht₀ j e he).mpr ht₁⟩
  have hclose : ((BundleDomain i).filter (fun t =>
      colorRank i (insert e (assembleColor t)) = colorRank i (assembleColor t))) =
      (BundleDomain i).filter (fun t => inClosure (bundleRow i j) (t j) e) := by
    ext t
    constructor <;> intro ht
    · obtain ⟨ht₀,ht₁⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht₀,(bundle_closure_equiv i t ht₀ j e he).mp ht₁⟩
    · obtain ⟨ht₀,ht₁⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht₀,(bundle_closure_equiv i t ht₀ j e he).mpr ht₁⟩
  constructor
  · rw [hselect, bundle_event i j (fun s : Finset Elem => e ∈ s)]
    exact h.1
  · rw [hclose, bundle_event i j (fun s : Finset Elem => inClosure (bundleRow i j) s e)]
    exact h.2

#print axioms colorSet_common_independent
#print axioms assembled_local_marginals
end MatroidPressure
