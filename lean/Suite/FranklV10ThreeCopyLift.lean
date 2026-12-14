import Suite.FranklV10ShiftTensor
import Suite.FranklV10ThreeCopySupport

namespace FranklV10ThreeCopyLift
open Finset FranklV10Coupling FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower FranklV10MaskedJointChain
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def duplicateArm (x : A×A) : A×A×A := (x.1,x.2,x.2)

def liftedTriple (P : A×A→ℝ) : A×A×A→ℝ := fiberMass univ P duplicateArm

theorem liftedTriple_normalized (P : A×A→ℝ) (hP : ∑ x,P x=1) : ∑ y,liftedTriple P y=1 := by
  rw [←hP]
  exact sum_fiberwise_of_maps_to
    (show (Finset.univ : Finset (A×A)).toSet.MapsTo duplicateArm (Finset.univ : Finset (A×A×A)) by intro _ _; simp) P

theorem liftedTriple_nonnegative (P : A×A→ℝ) (hp : ∀ x,0≤P x) (y : A×A×A) :
    0≤liftedTriple P y := mass_nonneg _ _ _ _ (fun x _ => hp x)

theorem liftedTriple_marginals (P : A×A→ℝ) (p : A→ℝ)
    (h1 : ∀ a,fiberMass univ P Prod.fst a=p a) (h2 : ∀ a,fiberMass univ P Prod.snd a=p a) :
    (∀ a,fiberMass univ (liftedTriple P) (fun y => y.1) a=p a) ∧
    (∀ a,fiberMass univ (liftedTriple P) (fun y => y.2.1) a=p a) ∧
    (∀ a,fiberMass univ (liftedTriple P) (fun y => y.2.2) a=p a) := by
  refine ⟨?_,?_,?_⟩ <;> intro a <;> unfold liftedTriple fiberMass at *
  · exact (fiber_coarsen univ P duplicateArm (fun y => y.1) a).symm.trans (h1 a)
  · exact (fiber_coarsen univ P duplicateArm (fun y => y.2.1) a).symm.trans (h2 a)
  · exact (fiber_coarsen univ P duplicateArm (fun y => y.2.2) a).symm.trans (h2 a)

/-- Exact fixed-law arity lift: duplicating the second arm preserves
the complete output law of an associative idempotent union. This
justifies comparison of the two- and three-arm maxima. -/
theorem liftedTriple_same_join (P : A×A→ℝ) (join : A→A→A)
    (hidem : ∀ a,join a a=a) (hassoc : ∀ a b c,join (join a b) c=join a (join b c))
    (a : A) :
    fiberMass univ (liftedTriple P) (fun y => join (join y.1 y.2.1) y.2.2) a =
      fiberMass univ P (fun x => join x.1 x.2) a := by
  unfold liftedTriple
  have he := (fiber_coarsen univ P duplicateArm (fun y => join (join y.1 y.2.1) y.2.2) a).symm
  change fiberMass univ (fiberMass univ P duplicateArm) (fun y => join (join y.1 y.2.1) y.2.2) a =
    fiberMass univ P (fun x => join x.1 x.2) a
  change fiberMass univ (fiberMass univ P duplicateArm) (fun y => join (join y.1 y.2.1) y.2.2) a =
    fiberMass univ P (fun x => join (join x.1 x.2) x.2) a at he
  simpa only [hassoc,hidem] using he

end
end FranklV10ThreeCopyLift
#print axioms FranklV10ThreeCopyLift.liftedTriple_marginals
#print axioms FranklV10ThreeCopyLift.liftedTriple_same_join
