import Suite.FranklV10WeightedBinaryGrid
import Suite.FranklV10WeightedActual

namespace FranklV10ExternalField
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10ActualPivot FranklV10PivotPricing FranklV10FullGrid FranklV10GridAverage
  FranklV10WeightedField FranklV10WeightedActual FranklV10WeightedBinaryGrid
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Original external-field inequality (8) for an antitone field on every
finite product of chains, with the actual max-exponential profile sum. -/
theorem external_field_all (Q : Finset (V→ℕ)) (m : V→ℕ) (f : (V→ℕ)→ℝ)
    (hm : ∀ j,1≤m j) (hQ : ∀ e∈Q,admissible m e) (hf : Antitone f) :
    harmonicScore Q m+mean m f ≤ log (partition (grid m) (answers Q) f) := by
  let n := (univ.filter (fun j => 1<m j)).card
  suffices h : ∀ k : ℕ, ∀ (b : V→ℕ) (S : Finset (V→ℕ)) (g : (V→ℕ)→ℝ),
    (univ.filter (fun j => 1<b j)).card=k → (∀ j,1≤b j) →
      (∀ e∈S,admissible b e) → Antitone g →
      harmonicScore S b+mean b g ≤ log (partition (grid b) (answers S) g)
  · exact h n m Q f rfl hm hQ hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b S g hk hB hS hg
    have hInd (d : V→ℕ) (T : Finset (V→ℕ)) (F : (V→ℕ)→ℝ)
      (hcard : (univ.filter (fun j => 1<d j)).card < (univ.filter (fun j => 1<b j)).card)
      (hd : ∀ j,1≤d j) (hT : ∀ e∈T,admissible d e) (hF : Antitone F) :
      harmonicScore T d+mean d F ≤ log (partition (grid d) (answers T) F) :=
        ih _ (hcard.trans_eq hk) _ _ _ rfl hd hT hF
    by_cases h₂ : ∀ j,b j≤2
    · exact weighted_binary_grid_harmonic hB h₂ hS g hg
    push_neg at h₂
    obtain ⟨j,hj⟩ := h₂
    by_cases he : ∃ i,1<b i ∧ Easy S b i
    · obtain ⟨i,hi,hE⟩ := he
      exact weighted_actual_pivot_from_induction S b i g hg hB hi hS hInd (easy_pays hS hB hi hE)
    · have hn : ∀ i,1<b i → ¬Easy S b i := fun i hi h => he ⟨i,hi,h⟩
      obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset V) b ⟨j,mem_univ j⟩
      have hmax : ∀ l,b l≤b i := fun l => hi l (mem_univ l)
      have hip : 3≤b i := (Nat.succ_le_of_lt hj).trans (hmax j)
      exact weighted_actual_pivot_from_induction S b i g hg hB (by omega) hS hInd
        (Or.inl (longest_pays hS hB hip hmax (no_easy_terminal_cap hn)))

/-- It suffices that the field be antitone on the given finite grid:
clipping extends it monotonically to the full input-coordinate type. -/
theorem external_field_on_grid (Q : Finset (V→ℕ)) (m : V→ℕ) (f : (V→ℕ)→ℝ)
    (hm : ∀ j,1≤m j) (hQ : ∀ e∈Q,admissible m e)
    (hf : AntitoneOn f (grid m : Set (V→ℕ))) :
    harmonicScore Q m+mean m f ≤ log (partition (grid m) (answers Q) f) := by
  let C : (V→ℕ)→(V→ℕ) := fun x j => min (max 1 (x j)) (m j)
  have hmC : Monotone C := by
    intro x y h j
    exact min_le_min_right _ (max_le_max_left _ (h j))
  have hC (x : V→ℕ) : C x∈grid m :=
    mem_grid.mpr (fun j => ⟨le_min (le_max_left _ _) (hm j),min_le_right _ _⟩)
  have hId (x : V→ℕ) (hx : x∈grid m) : C x=x := by
    ext j
    have hh := mem_grid.mp hx j
    simp [C,max_eq_right hh.1,min_eq_left hh.2]
  let g : (V→ℕ)→ℝ := f∘C
  have hg : Antitone g := fun x y h => hf (hC x) (hC y) (hmC h)
  have he (x : V→ℕ) (hx : x∈grid m) : g x=f x := congrArg f (hId x hx)
  have hmean : mean m g=mean m f := by
    unfold mean
    rw [sum_congr rfl he]
  have h := external_field_all Q m g hm hQ hg
  rwa [hmean,FranklV10WeightedRow.partition_congr_field _ _ _ _ he] at h

end
end FranklV10ExternalField
#print axioms FranklV10ExternalField.external_field_all

#print axioms FranklV10ExternalField.external_field_on_grid
