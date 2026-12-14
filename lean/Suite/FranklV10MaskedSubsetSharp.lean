import Suite.FranklV10MaskedSubsetDeficit

namespace FranklV10MaskedSubsetSharp
open Finset FranklV10MaskedConstants FranklV10MaskedCoarsen FranklV10MaskedJointChain
open FranklV10MaskedObsChain FranklV10MaskedSubsetDeficit
noncomputable section
variable {I W : Type*} [DecidableEq I]

def informationWith (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool) (T : Finset I) (i : I) :=
  bitEntropy (∑ w∈Ω.filter (fun w => f w i=true),p w)-
    conditionalEntropy Ω p (fun w => f w i) (viewSubset T f)

theorem informationWith_mono (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool) (S T : Finset I)
    (hST : S⊆T) (i : I) (hp : ∀ w∈Ω,0≤p w) :
    informationWith Ω p f S i ≤ informationWith Ω p f T i := by
  let c (view : {j : I // j∈T}→Bool) : {j : I // j∈S}→Bool := fun j => view ⟨j.1,hST j.2⟩
  have h := conditional_entropy_coarsen Ω p hp (fun w => f w i) (viewSubset T f) c
  exact sub_le_sub_left h _

/-- Exact improved increment charge in (9): information in one new
site about all the other sites bounds the increment for every subset. -/
theorem sharper_subset_increment (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool)
    (hp : ∀ w∈Ω,0≤p w) (S T : Finset I) (i : I) (hS : S⊆T) (hi : i∉S) :
    subsetTotalCorrelation Ω p f (insert i S)-subsetTotalCorrelation Ω p f S≤
      informationWith Ω p f T i := by
  have h := informationWith_mono Ω p f S T hS i hp
  have hh : subsetTotalCorrelation Ω p f (insert i S)-subsetTotalCorrelation Ω p f S=
      informationWith Ω p f S i := by
    unfold subsetTotalCorrelation informationWith
    rw [sum_insert hi,subset_view_insert_entropy Ω p S f i hi,
      observation_bit_append Ω p _ _ hp]
    ring
  rwa [hh]

end
end FranklV10MaskedSubsetSharp
#print axioms FranklV10MaskedSubsetSharp.sharper_subset_increment
