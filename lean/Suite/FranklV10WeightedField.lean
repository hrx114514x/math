import Suite.FranklPivotProfiles
import Mathlib.Analysis.SpecialFunctions.Exp

namespace FranklV10WeightedField
open Finset Real
open scoped Classical
noncomputable section

variable {P X : Type*} [DecidableEq P] [DecidableEq X]

/-- The cardinality lemma survives replacing cardinality by nonnegative
profile weights, with row-specific weights bounded by the full-grid weight. -/
theorem pivot_row_weighted (T : Finset P) (row dist : ℕ → Finset P) (k : ℕ)
    (hr : row k ⊆ T) (hs : ∀ i<k,dist i⊆row i) (hT : ∀ i<k,row i⊆T)
    (hd : ∀ i≤k,∀ j≤k,i<j → Disjoint (dist i) (row j))
    (W : P→ℝ) (hW : ∀ p∈T,0≤W p) (B D : ℕ→P→ℝ)
    (hB : ∀ p∈row k,B k p≤W p) (hD : ∀ i<k,∀ p∈dist i,D i p≤W p) :
    (∑ p ∈ row k,B k p)+(∑ i ∈ range k,∑ p ∈ dist i,D i p) ≤ ∑ p ∈ T,W p := by
  have hpair : ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint dist := by
    intro i hi j hj hij
    simp only [mem_coe,mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hd i hi.le j hj.le h).mono_right (hs j hj)
    · exact ((hd j hj.le i hi.le h).mono_right (hs i hi)).symm
  have hDj : Disjoint (row k) ((range k).biUnion dist) := by
    rw [Finset.disjoint_left]
    intro p hp hpa
    obtain ⟨i,hi,hdip⟩ := mem_biUnion.mp hpa
    have hi' := mem_range.mp hi
    exact (Finset.disjoint_left.mp (hd i hi'.le k le_rfl hi')) hdip hp
  calc
    _ ≤ (∑ p ∈ row k,W p)+(∑ i ∈ range k,∑ p ∈ dist i,W p) := by
      apply add_le_add (sum_le_sum hB)
      exact sum_le_sum (fun i hi => sum_le_sum (hD i (mem_range.mp hi)))
    _ = ∑ p ∈ row k ∪ (range k).biUnion dist,W p := by
      rw [← sum_biUnion hpair,sum_union hDj]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => hW p hp)
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact hr hp
      · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
        exact hT i (mem_range.mp hi) (hs i (mem_range.mp hi) hpi)

def profileWeight (S : Finset X) (profile : X→P) (f : X→ℝ) (p : P) : ℝ :=
  if h : (S.filter (fun x => profile x=p)).Nonempty then
    exp ((S.filter (fun x => profile x=p)).sup' h f) else 0

def partition (S : Finset X) (profile : X→P) (f : X→ℝ) : ℝ :=
  ∑ p ∈ S.image profile,profileWeight S profile f p

theorem profileWeight_nonneg (S : Finset X) (profile : X→P) (f : X→ℝ) (p : P) :
    0≤profileWeight S profile f p := by unfold profileWeight; split_ifs <;> positivity

theorem profileWeight_mono {S T : Finset X} (h : S⊆T) (profile : X→P) (f : X→ℝ) (p : P) :
    profileWeight S profile f p ≤ profileWeight T profile f p := by
  by_cases hs : (S.filter (fun x => profile x=p)).Nonempty
  · have hST : S.filter (fun x => profile x=p) ⊆ T.filter (fun x => profile x=p) :=
      filter_subset_filter _ h
    have ht := hs.mono hST
    rw [profileWeight,dif_pos hs,profileWeight,dif_pos ht,exp_le_exp]
    exact sup'_mono f hST hs
  · rw [profileWeight,dif_neg hs]
    exact profileWeight_nonneg _ _ _ _

theorem partition_mono {S T : Finset X} (h : S⊆T) (profile : X→P) (f : X→ℝ) :
    partition S profile f ≤ partition T profile f := by
  unfold partition
  refine (sum_le_sum (fun p _ => profileWeight_mono h profile f p)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (image_subset_image h)
    (fun p _ _ => profileWeight_nonneg T profile f p)

/-- The actual external-field partition inequality at a pivot, before
using monotonicity of the external field and its conditional averages. -/
theorem pivot_partition_bound (S : Finset X) (row dist : ℕ→Finset X) (k : ℕ)
    (hRow : ∀ i≤k,row i⊆S) (hDist : ∀ i<k,dist i⊆row i) (profile : X→P) (f : X→ℝ)
    (hSep : ∀ i≤k,∀ j≤k,i<j → Disjoint ((dist i).image profile) ((row j).image profile)) :
    partition (row k) profile f + ∑ i ∈ range k,partition (dist i) profile f ≤ partition S profile f := by
  apply pivot_row_weighted (S.image profile)
    (fun i => (row i).image profile) (fun i => (dist i).image profile) k
    (image_subset_image (hRow k le_rfl))
    (fun i hi => image_subset_image (hDist i hi))
    (fun i hi => image_subset_image (hRow i hi.le))
    hSep (profileWeight S profile f) (fun p _ => profileWeight_nonneg _ _ _ _)
    (fun i => profileWeight (row i) profile f) (fun i => profileWeight (dist i) profile f)
  · exact fun p _ => profileWeight_mono (hRow k le_rfl) profile f p
  · exact fun i hi p _ => profileWeight_mono ((hDist i hi).trans (hRow i hi.le)) profile f p

/-- Shortening a uniform finite interval from the right increases the
mean of an antitone field; no analytic approximation or sampling. -/
theorem antitone_uniform_prefix_average (f : ℕ→ℝ) (hf : Antitone f)
    (n m : ℕ) (hn : 0<n) (hnm : n≤m) :
    (∑ j ∈ range m,f j)/(m:ℝ) ≤ (∑ j ∈ range n,f j)/(n:ℝ) := by
  let r := m-n
  let A := (∑ j ∈ range n,f j)/(n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hm' : 0<(m:ℝ) := by exact_mod_cast (hn.trans_le hnm)
  have hr : m=n+r := by dsimp [r]; omega
  have hinit : f (n-1)≤A := by
    apply (le_div_iff₀ hn').mpr
    calc
      _ = ∑ _ ∈ range n,f (n-1) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by apply sum_le_sum; intro i hi; exact hf (by have := mem_range.mp hi; omega)
  have htail : (∑ i ∈ range r,f (n+i)) ≤ (r:ℝ)*A := by
    calc
      _ ≤ ∑ _ ∈ range r,A := by
        apply sum_le_sum; intro i _
        exact (hf (by omega : n-1≤n+i)).trans hinit
      _ = _ := by simp [nsmul_eq_mul]
  apply (div_le_iff₀ hm').mpr
  conv_lhs => rw [hr,sum_range_add]
  have hA : (∑ j ∈ range n,f j) = (n:ℝ)*A := by dsimp [A]; field_simp
  change (∑ j ∈ range n,f j)+(∑ i ∈ range r,f (n+i)) ≤ A*(m:ℝ)
  rw [hA]
  have hR : (m:ℝ)=(n:ℝ)+(r:ℝ) := by exact_mod_cast hr
  nlinarith only [htail,congrArg (fun t : ℝ => A*t) hR]

end
end FranklV10WeightedField
#print axioms FranklV10WeightedField.pivot_partition_bound
#print axioms FranklV10WeightedField.antitone_uniform_prefix_average
