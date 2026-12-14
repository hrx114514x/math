import Suite.MatroidV22PrivateLightSlotBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V G : Type} [Fintype V] [DecidableEq V]

/-- After the first clipping, a single overloaded owner leaves a
strict two-fifths residual for all other slots. After the second
clipping with the proven saving, every other owner remains below
the three-fifths test, without comparing the number of groups. -/
theorem private_unique_high_deficit_other_caps
    (own : G → Finset V) (hDis : Set.PairwiseDisjoint (Set.univ : Set G) own)
    (δ₁ δ₂ : V → ℝ) (h₁ : ∀ v,0≤δ₁ v) (h₂ : ∀ v,0≤δ₂ v)
    (k : ℝ) (hk : 100001≤k)
    (hTotal : (∑ v : V,δ₁ v)≤k)
    (g : G) (hHigh : 3*k/5<(∑ v∈own g,δ₁ v))
    (hNew : (∑ v∈Finset.univ\own g,δ₂ v)≤101/100+2+k/20) :
    (∑ v∈Finset.univ\own g,δ₁ v)<2*k/5 ∧
      ∀ j, j≠g → (∑ v∈own j,(δ₁ v+δ₂ v))<3*k/5 := by
  classical
  have hDecomp : (∑ v∈own g,δ₁ v)+(∑ v∈Finset.univ\own g,δ₁ v)=∑ v : V,δ₁ v := by
    have hEq : own g ∪ (Finset.univ\own g)=Finset.univ := by ext v; simp
    have hd : Disjoint (own g) (Finset.univ\own g) := by
      rw [Finset.disjoint_left]
      exact fun v hv hw => (Finset.mem_sdiff.mp hw).2 hv
    rw [← Finset.sum_union hd,hEq]
  have hOld : (∑ v∈Finset.univ\own g,δ₁ v)<2*k/5 := by linarith only [hDecomp,hTotal,hHigh]
  refine ⟨hOld,?_⟩
  intro j hj
  have hjSub : own j⊆Finset.univ\own g := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.disjoint_left.mp
      (hDis (Set.mem_univ j) (Set.mem_univ g) hj)) hv⟩
  have hA := Finset.sum_le_sum_of_subset_of_nonneg hjSub (fun v _ _ => h₁ v)
  have hB := Finset.sum_le_sum_of_subset_of_nonneg hjSub (fun v _ _ => h₂ v)
  rw [Finset.sum_add_distrib]
  linarith only [hOld,hA,hB,hNew,hk]

#print axioms private_unique_high_deficit_other_caps
end
end MatroidBounds
