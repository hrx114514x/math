import Suite.FranklV22YZExteriorActualMarkedMoments

namespace FranklV22YZExteriorActualPhysicalMarkedReceipt
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedSingleReturn
open Classical
open scoped BigOperators
variable {A P : Type*} [Fintype A] [Fintype P]

def finiteReceipt {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool) (z : A×A) :
    (Fin M→Fin 3) × (Fin N→Bool) :=
  (countPrefix (H z.1) (H z.2), fun j=>X z.1 j || X z.2 j)

theorem actual_physical_marks {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N)
    (defaultPair : A×A) (eps U : ℝ) :
    let om := fun a=> !(X a i)
    let q := bandMoment p pre om (high eps U) true
    let ell := bandMoment p pre om (low eps) false
    let leak := bandMoment p pre om (low eps) true
    let m := oneReturnEvent p (fun a=>om a=true)
    let x := fun a=>forecast p pre om (pre a)
    let w := fun z : A×A=>p z.1*p z.2
    let receipt := finiteReceipt H X
    let t := fun r=>commonLaw w receipt defaultPair r
    (2*q*ell)^3/(1-m^2)^2 ≤
      (∑ r,(if r.2 i then commonMass w receipt r else 0)*
          returnRectangle (t r) (fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z))
    ∧ (∑ r,commonMass w receipt r*
          returnRectangle (t r) (fun (j : Fin 3) z=>if j=0 then markedOmission eps U x om z else marked eps U x z))
       ≤2*q*leak := by
  apply actual_original_marked_moments p p0 p1 pre (fun a=> !(X a i)) eps U
    (finiteReceipt H X) defaultPair (fun r=>r.2 i)
  intro z
  change (X z.1 i || X z.2 i)= !(!(X z.1 i) && !(X z.2 i))
  cases E : X z.1 i <;> cases F : X z.2 i <;> rfl

end FranklV22YZExteriorActualPhysicalMarkedReceipt
#print axioms FranklV22YZExteriorActualPhysicalMarkedReceipt.actual_physical_marks
