import Suite.FranklV10MaskedObsChain

namespace FranklV10MaskedObserveInjective
open Finset Function FranklV10Coupling FranklV10MaskedCoarsen FranklV10MaskedJointChain
noncomputable section

/-- Shannon entropy of a finite observation is invariant under actual
injective coding into a larger alphabet, including zero-mass symbols. -/
theorem observation_entropy_injective {W A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (S : Finset W) (p : W→ℝ) (f : W→A)
    (e : A→B) (he : Injective e) :
    obsEntropy S p (e ∘ f)=obsEntropy S p f := by
  unfold obsEntropy
  let T := (Finset.univ : Finset A).image e
  let H := fun b => entropyTerm (fiberMass S p (e ∘ f) b)
  have hzero (b : B) (hb : b∉T) : H b=0 := by
    have hmass : fiberMass S p (e ∘ f) b=0 := by
      unfold fiberMass
      apply sum_eq_zero
      intro w hw
      have hh := (mem_filter.mp hw).2
      exact (hb (mem_image.mpr ⟨f w,mem_univ _,hh⟩)).elim
    simp [H,hmass,entropyTerm]
  have hh : (∑ b∈T,H b)=(∑ b : B,H b) :=
    sum_subset (subset_univ _) (fun b _ hb => hzero b hb)
  change (∑ b : B,H b)=_
  rw [← hh]
  unfold T
  rw [sum_image (fun u _ v _ huv => he huv)]
  apply sum_congr rfl
  intro a _
  unfold H
  congr 1
  unfold fiberMass
  congr 1
  ext w
  simp [he.eq_iff]

end
end FranklV10MaskedObserveInjective
#print axioms FranklV10MaskedObserveInjective.observation_entropy_injective
