import Suite.FranklPivotProfiles
import Suite.FranklPivotAccounting

namespace FranklPivotAssembly
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def row (inputs : Finset (V → ℕ)) (i : V) (k : ℕ) : Finset (V → ℕ) :=
  inputs.filter (fun u => u i = k+1)

def distinguished (inputs : Finset (V → ℕ)) (i : V) (w : ℕ → (V → ℕ))
    (s : Finset ℕ) (k : ℕ) : Finset (V → ℕ) :=
  if k ∈ s then (row inputs i k).filter (fun u => u ≤ w k) else ∅

/-- Actual arbitrary-dimensional profile counting, also when some
pivot thresholds have no witness; those rows contribute zero distinguished
profiles, not a phantom query. -/
theorem sparse_pivot_card (Q inputs : Finset (V → ℕ)) (i : V) (k : ℕ)
    (w : ℕ → (V → ℕ)) (s : Finset ℕ) (hw : ∀ h ∈ s, w h ∈ Q ∧ w h i = h+1) :
    ((row inputs i k).image (FranklThreshold.answers Q)).card +
      ∑ h ∈ range k, ((distinguished inputs i w s h).image (FranklThreshold.answers Q)).card
      ≤ (inputs.image (FranklThreshold.answers Q)).card := by
  let p := FranklThreshold.answers Q
  let r := row inputs i
  let D := distinguished inputs i w s
  change ((r k).image p).card + ∑ h ∈ range k, ((D h).image p).card ≤ (inputs.image p).card
  apply FranklPivotProfiles.pivot_row_card (inputs.image p)
    (fun h => (r h).image p) (fun h => (D h).image p) k
  · exact image_subset_image (filter_subset _ _)
  · intro h _
    apply image_subset_image
    change distinguished inputs i w s h ⊆ row inputs i h
    unfold distinguished
    split_ifs
    · exact filter_subset _ _
    · exact empty_subset _
  · intro h _
    exact image_subset_image (filter_subset _ _)
  · intro h h₁ j h₂ hh
    by_cases hs : h ∈ s
    · have hw' := hw h hs
      rw [Finset.disjoint_left]
      intro z hzD hzR
      change z ∈ (distinguished inputs i w s h).image p at hzD
      simp only [distinguished, if_pos hs] at hzD
      obtain ⟨u,hu,he⟩ := mem_image.mp hzD
      obtain ⟨v,hv,hf⟩ := mem_image.mp hzR
      have hu' : u ≤ w h := (mem_filter.mp hu).2
      have hv' : v i = j+1 := (mem_filter.mp hv).2
      have hpass : w h ∈ p u := mem_filter.mpr ⟨hw'.1,hu'⟩
      rw [he, ← hf] at hpass
      have hg : v i ≤ w h i := (mem_filter.mp hpass).2 i
      rw [hv',hw'.2] at hg
      exact (not_le_of_gt (Nat.succ_lt_succ hh)) hg
    · change Disjoint ((distinguished inputs i w s h).image p) ((r j).image p)
      simp [distinguished, hs]

/-- The actual weighted-cardinality assembly at a pivot: arbitrary
rowwise inductive bounds combine with the scalar prefix estimate; the
average of row scores is exactly the original nonpivot contribution. -/
theorem pivot_log_card_assembly {A : Type*} (S : Finset A) (e : A → ℕ) (w : A → ℝ)
    (Q inputs : Finset (V → ℕ)) (i : V) (m k : ℕ)
    (q : ℕ → (V → ℕ)) (s : Finset ℕ) (hw : ∀ h ∈ s, q h ∈ Q ∧ q h i = h+1)
    (he : ∀ a ∈ S, e a ≤ m) (c : ℕ → ℝ) (W : ℝ)
    (hrow : exp (FranklPivotAccounting.rowScore S e w k) ≤
      (((row inputs i k).image (FranklThreshold.answers Q)).card : ℝ))
    (hdis : ∀ h < k, c h * exp (FranklPivotAccounting.rowScore S e w h) ≤
      (((distinguished inputs i q s h).image (FranklThreshold.answers Q)).card : ℝ))
    (hscalar :
      (∑ h ∈ range m, FranklPivotAccounting.rowScore S e w h)/(m : ℝ) + W ≤
        log (exp (FranklPivotAccounting.rowScore S e w k) +
          ∑ h ∈ range k, c h * exp (FranklPivotAccounting.rowScore S e w h)))
    (hpos : 0 < exp (FranklPivotAccounting.rowScore S e w k) +
          ∑ h ∈ range k, c h * exp (FranklPivotAccounting.rowScore S e w h)) :
    (∑ a ∈ S, ((e a:ℝ)/(m:ℝ))*w a) + W ≤
      log ((inputs.image (FranklThreshold.answers Q)).card : ℝ) := by
  rw [← FranklPivotAccounting.average_rowScore S e w m he]
  apply hscalar.trans
  apply Real.log_le_log hpos
  have hcard := sparse_pivot_card Q inputs i k q s hw
  have hcard' : ((((row inputs i k).image (FranklThreshold.answers Q)).card : ℝ)) +
      ∑ h ∈ range k, (((distinguished inputs i q s h).image
         (FranklThreshold.answers Q)).card : ℝ) ≤
      ((inputs.image (FranklThreshold.answers Q)).card : ℝ) := by
    exact_mod_cast hcard
  exact (add_le_add hrow (Finset.sum_le_sum (fun h hh => hdis h (mem_range.mp hh)))).trans hcard'

end
end FranklPivotAssembly

#print axioms FranklPivotAssembly.sparse_pivot_card
#print axioms FranklPivotAssembly.pivot_log_card_assembly
