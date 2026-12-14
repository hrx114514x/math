import Suite.FranklV10ExternalField
import Suite.FranklV10CouplingEntropy

namespace FranklV10CouplingGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10GridAverage
  FranklV10WeightedField FranklV10WeightedRow FranklV10PartitionRelabel
  FranklV10Coupling FranklV10CouplingEntropy FranklV10ExternalField
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev GridInput (m : V→ℕ) := ↥(grid m)
abbrev GridProfile (Q : Finset (V→ℕ)) (m : V→ℕ) := ↥((grid m).image (answers Q))

def profile (Q : Finset (V→ℕ)) (m : V→ℕ) (x : GridInput m) : GridProfile Q m :=
  ⟨answers Q x.1,mem_image_of_mem _ x.2⟩

theorem typed_external_field (Q : Finset (V→ℕ)) (m : V→ℕ) (hm : ∀ j,1≤m j)
    (hQ : ∀ e∈Q,admissible m e) (F : GridInput m→ℝ) (hF : Antitone F) :
    harmonicScore Q m+(∑ x,F x)/(Fintype.card (GridInput m):ℝ) ≤
      log (partition univ (profile Q m) F) := by
  let C : (V→ℕ)→GridInput m := fun x =>
    ⟨fun j => min (max 1 (x j)) (m j),
      mem_grid.mpr (fun j => ⟨le_min (le_max_left _ _) (hm j),min_le_right _ _⟩)⟩
  let f := F∘C
  have hf : Antitone f := by
    intro x y h
    apply hF
    intro j
    exact min_le_min_right _ (max_le_max_left _ (h j))
  have h := external_field_all Q m f hm hQ hf
  have hC (x : GridInput m) : C x.1=x := by
    apply Subtype.ext
    funext j
    have hx := mem_grid.mp x.2 j
    simp [C,max_eq_right hx.1,min_eq_left hx.2]
  have hImage : (univ.image (Subtype.val : GridInput m→(V→ℕ)))=grid m := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨y,hy⟩,_,rfl⟩ := mem_image.mp hx
      exact hy
    · intro hx; exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  have hmean : mean m f=(∑ x,F x)/(Fintype.card (GridInput m):ℝ) := by
    unfold mean
    conv_lhs => rw [← hImage,sum_image (fun _ _ _ _ h => Subtype.ext h),
      card_image_of_injective _ Subtype.val_injective,card_univ]
    simp [f,hC]
  have hpart : partition (grid m) (answers Q) f=partition univ (profile Q m) F := by
    conv_lhs => rw [← hImage,partition_image]
    have hF' (x : GridInput m) (_ : x∈(univ : Finset (GridInput m))) :
        (f∘Subtype.val) x=F x := by simp [f,hC]
    rw [partition_congr_field _ _ _ _ hF']
    apply partition_relabel
    intro x hx y hy
    exact ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩
  rwa [hmean,hpart] at h

/-- A uniform coordinatewise upper input can be coupled to a dominated
input having at least the original harmonic profile entropy, §5. -/
theorem grid_entropy_coupling (Q : Finset (V→ℕ)) (m : V→ℕ)
    (hm : ∀ j,1≤m j) (hQ : ∀ e∈Q,admissible m e) :
    ∃ K∈admissibleKernel (GridInput m),
      harmonicScore Q m ≤ entropy (profile Q m) 0 K := by
  letI : Nonempty (GridInput m) := ⟨⟨fun _ => 1,mem_grid.mpr (fun j => ⟨le_rfl,hm j⟩)⟩⟩
  exact entropy_coupling (profile Q m) (harmonicScore Q m) (typed_external_field Q m hm hQ)

end
end FranklV10CouplingGrid
#print axioms FranklV10CouplingGrid.grid_entropy_coupling
