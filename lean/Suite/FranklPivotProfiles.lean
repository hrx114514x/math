import Suite.FranklThreshold
import Mathlib.Tactic

namespace FranklPivotProfiles

open Finset
open scoped Classical

noncomputable section

variable {P : Type*} [DecidableEq P]

/-- In the pivot induction of chains/exact.md §3, distinguishable profiles from
an earlier row may safely be counted in addition to all profiles on a later row. -/
theorem pivot_row_card (T : Finset P) (row dist : ℕ → Finset P) (k : ℕ)
    (hr : row k ⊆ T)
    (hs : ∀ i < k, dist i ⊆ row i)
    (hT : ∀ i < k, row i ⊆ T)
    (hd : ∀ i ≤ k, ∀ j ≤ k, i < j → Disjoint (dist i) (row j)) :
    (row k).card + ∑ i ∈ range k, (dist i).card ≤ T.card := by
  have hpair : ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint dist := by
    intro i hi j hj hij
    simp only [mem_coe, mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hd i hi.le j hj.le h).mono_right (hs j hj)
    · exact ((hd j hj.le i hi.le h).mono_right (hs i hi)).symm
  have hDj : Disjoint (row k) ((range k).biUnion dist) := by
    rw [Finset.disjoint_left]
    intro p hp hpa
    obtain ⟨i,hi,hdip⟩ := mem_biUnion.mp hpa
    have hi' := mem_range.mp hi
    exact (Finset.disjoint_left.mp (hd i hi'.le k le_rfl hi')) hdip hp
  rw [← Finset.card_biUnion hpair, ← Finset.card_union_of_disjoint hDj]
  apply Finset.card_le_card
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact hr hp
  · obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
    exact hT i (mem_range.mp hi) (hs i (mem_range.mp hi) hp)

/-- A pivot's witness query answers true on its distinguished profiles. If
all its inputs in later rows answer that query false, those outputs are disjoint. -/
theorem witness_distinguishes {A Q : Type*} [DecidableEq Q]
    (profile : A → Finset Q) (out : ℕ → Finset A)
    (i j : ℕ) (q : Q)
    (hi : ∀ a ∈ out i, q ∈ profile a)
    (hj : ∀ a ∈ out j, q ∉ profile a)
    [DecidableEq A] :
    Disjoint ((out i).image profile) ((out j).image profile) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,hba⟩ := mem_image.mp hq
  exact hj b hb (hba.symm ▸ hi a ha)

/-- Exact profile counts for an actual query system, before introducing
inductive lower bounds via row restriction.  Coordinates are one-based as
in FranklThreshold.answers, while the row index is zero-based here. -/
theorem query_profile_pivot_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q inputs : Finset (V → ℕ)) (i : V) (k : ℕ) (w : ℕ → (V → ℕ))
    (hw : ∀ h < k, w h ∈ Q ∧ w h i = h+1) :
    ((inputs.filter (fun u => u i = k+1)).image (FranklThreshold.answers Q)).card +
      ∑ h ∈ range k, ((inputs.filter (fun u => u i = h+1 ∧ u ≤ w h)).image
          (FranklThreshold.answers Q)).card
      ≤ (inputs.image (FranklThreshold.answers Q)).card := by
  let p := FranklThreshold.answers Q
  let row := fun h => inputs.filter (fun u => u i = h+1)
  let D := fun h => inputs.filter (fun u => u i = h+1 ∧ u ≤ w h)
  change ((row k).image p).card + ∑ h ∈ range k, ((D h).image p).card ≤ (inputs.image p).card
  apply pivot_row_card (inputs.image p) (fun h => (row h).image p) (fun h => (D h).image p) k
  · exact image_subset_image (filter_subset _ _)
  · intro h hh
    apply image_subset_image
    intro u hu
    have hu' := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu'.1,hu'.2.1⟩
  · intro h hh
    exact image_subset_image (filter_subset _ _)
  · intro h h₁ j h₂ hh
    have hw' := hw h (hh.trans_le h₂)
    rw [Finset.disjoint_left]
    intro z hzD hzR
    obtain ⟨u,hu,he⟩ := mem_image.mp hzD
    obtain ⟨v,hv,hf⟩ := mem_image.mp hzR
    have hu' : u ≤ w h := (mem_filter.mp hu).2.2
    have hv' : v i = j+1 := (mem_filter.mp hv).2
    have hpass : w h ∈ p u := mem_filter.mpr ⟨hw'.1,hu'⟩
    rw [he, ← hf] at hpass
    have hg : v i ≤ w h i := (mem_filter.mp hpass).2 i
    rw [hv',hw'.2] at hg
    exact (not_le_of_gt (Nat.succ_lt_succ hh)) hg

/-- Pay the common lower bound on the two specified savings in §3. -/
theorem two_savings {A : Type*} [DecidableEq A]
    (S : Finset A) (L U : A → ℝ) {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hu : ∀ x ∈ S, L x ≤ U x) (d : ℝ)
    (hda : d/4 ≤ U a - L a) (hdb : d/4 ≤ U b - L b) :
    (∑ x ∈ S, L x) ≤ (∑ x ∈ S, U x) - d/2 := by
  have hsubset : ({a,b} : Finset A) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hh : (∑ x ∈ ({a,b} : Finset A), (U x - L x)) ≤
      ∑ x ∈ S, (U x - L x) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro i hi _
    exact sub_nonneg.mpr (hu i hi)
  rw [Finset.sum_sub_distrib] at hh
  simp [Finset.sum_insert, hab] at hh
  linarith

/-- If every factor is at least z>0, all factors outside at most one special
axis equal one; consequently the product cannot be strictly below z. -/
theorem two_short_axes {A : Type*} [DecidableEq A] (S : Finset A)
    (f : A → ℝ) {z : ℝ} (hz : z ≤ 1) (hf : ∀ i ∈ S, z ≤ f i)
    (hp : (∏ i ∈ S, f i) < z) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a ≠ 1 ∧ f b ≠ 1 := by
  have hnon : ∃ a ∈ S, f a ≠ 1 := by
    by_contra hn
    push_neg at hn
    have h1 := Finset.prod_eq_one hn
    rw [h1] at hp
    exact (not_lt_of_ge hz) hp
  obtain ⟨a,ha,hfa⟩ := hnon
  by_contra h
  push_neg at h
  have hrest : ∀ b ∈ S.erase a, f b = 1 := by
    intro b hb
    exact h a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm hfa
  have hEq := Finset.prod_erase_mul S f ha
  rw [Finset.prod_eq_one hrest, one_mul] at hEq
  exact (not_lt_of_ge (hf a ha)) (hEq.symm ▸ hp)

end
end FranklPivotProfiles

#print axioms FranklPivotProfiles.pivot_row_card
#print axioms FranklPivotProfiles.query_profile_pivot_bound
#print axioms FranklPivotProfiles.two_savings
#print axioms FranklPivotProfiles.two_short_axes
