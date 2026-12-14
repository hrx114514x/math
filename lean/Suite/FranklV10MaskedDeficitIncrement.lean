import Suite.FranklV10MaskedObsChain
import Suite.FranklV10MaskedInfoLocal
import Suite.FranklV10MaskedJensen

namespace FranklV10MaskedDeficitIncrement
open Finset FranklV10MaskedConstants FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower
open FranklV10MaskedJointChain FranklV10MaskedObsChain FranklV10MaskedJensen
open FranklV10MaskedTower
noncomputable section
variable {W A : Type*} [DecidableEq A] [Fintype A]

theorem conditional_entropy_nonneg (S : Finset W) (p : W→ℝ) (f : W→A) (b : W→Bool)
    (hp : ∀ w∈S,0≤p w) :
    0≤conditionalEntropy S p b f := by
  unfold conditionalEntropy
  apply sum_nonneg
  intro a ha
  let m := fiberMass S p f a
  let q := fiberMass (S.filter (fun w => b w=true)) p f a
  have hm : 0≤m := mass_nonneg _ _ _ _ hp
  have hq : 0≤q := mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1)
  have hq' : q≤m := mass_mono _ _ _ _ _ hp (filter_subset _ _)
  have hh := posterior_unit hm hq hq'
  exact mul_nonneg hm (bit_entropy_nonneg hh.1 hh.2)

theorem entropy_deficit_append (S : Finset W) (p : W→ℝ) (f : W→A) (b : W→Bool)
    (hp : ∀ w∈S,0≤p w) (hP : ∑ w∈S,p w=1) :
    let r := ∑ w∈S.filter (fun w => b w=true),p w
    let I := bitEntropy r-(obsEntropy S p (fun w => (f w,b w))-obsEntropy S p f)
    0≤I ∧ I≤bitEntropy r := by
  dsimp only
  rw [observation_bit_append S p f b hp,add_sub_cancel_left]
  have h0 := conditional_entropy_nonneg S p f b hp
  have h1 := conditional_entropy_coarsen S p hp b f (fun _ => ())
  have he : conditionalEntropy S p b (fun _ => ())=
      bitEntropy (∑ w∈S.filter (fun w => b w=true),p w) := by
    unfold conditionalEntropy fiberMass
    simp [hP]
  change conditionalEntropy S p b f≤conditionalEntropy S p b (fun _ => ()) at h1
  rw [he] at h1
  exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩

end
end FranklV10MaskedDeficitIncrement
#print axioms FranklV10MaskedDeficitIncrement.entropy_deficit_append
