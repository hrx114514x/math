import Suite.FranklV22YZExteriorActualMarkedSingleReturn
import Suite.FranklV22YZExteriorActualMarkedReceiptTower

namespace FranklV22YZExteriorActualMarkedMoments
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualMarkedSingleReturn
open FranklV22YZExteriorActualMarkedReceiptTower
open scoped BigOperators
open Classical
variable {A P R : Type*} [Fintype A] [Fintype P] [Fintype R]

noncomputable def bandMoment (p : A→ℝ) (pre : A→P) (om : A→Bool)
    (band : ℝ→Prop) (b : Bool) : ℝ := by
  classical
  exact ∑ h,if band (forecast p pre om h) then prefixMass p pre h *
    (if b then forecast p pre om h else 1-forecast p pre om h) else 0

theorem om_pair_law_normalized (p : A→ℝ) (p1 : ∑ a,p a=1) :
    (∑ z : A×A,p z.1*p z.2)=1 := by
  rw [Fintype.sum_prod_type]
  simp [←mul_sum,p1]

/-- Actual subprobability mass of union presence for independent original arms. -/
theorem literal_union_presence_mass (p : A→ℝ) (p1 : ∑ a,p a=1) (om : A→Bool) :
    oneReturnEvent (fun z : A×A=>p z.1*p z.2) (fun z=>(!(om z.1 && om z.2))=true)=
      1-(oneReturnEvent p (fun a=>om a=true))^2 := by
  classical
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let E : A×A→Prop := fun z=> (!(om z.1 && om z.2))=true
  let O : A×A→Prop := fun z=>om z.1=true ∧ om z.2=true
  change oneReturnEvent w E=_
  have EO : ∀ z : A×A, E z∨O z := by
    intro z
    cases H : om z.1 <;> cases J : om z.2 <;> simp [E,O,H,J]
  have D : ∀ z : A×A, E z→O z→False := by
    intro z L H
    simpa [E,H.1,H.2] using L
  have B := event_disjoint_add w E O D
  have C : oneReturnEvent w (fun z=>E z∨O z)=1 := by
    simpa [oneReturnEvent,EO,w] using om_pair_law_normalized p p1
  rw [C] at B
  have V : oneReturnEvent w O = (oneReturnEvent p (fun a=>om a=true))^2 := by
    simpa [w,O,pow_two] using event_prod p (fun a=>om a=true) (fun a=>om a=true)
  linarith only [B,V]

/-- B.3 Step 2's η, ξ and (1-m^2) are actual moments on the
original independent predecessor laws. The three-return increment uses
high sole omission in return 0 and marked split in the other two. The
omission debit only counts marked union omission in the first return, with
the other two still required to be marked. No entropy-price input is used. -/
theorem actual_original_marked_moments (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (om : A→Bool) (eps U : ℝ)
    (rec : A×A→R) (defaultPair : A×A) (T : R→Bool)
    (literal_union_bit : ∀ z,T (rec z)= !(om z.1 && om z.2)) :
    let q := bandMoment p pre om (high eps U) true
    let ell := bandMoment p pre om (low eps) false
    let leak := bandMoment p pre om (low eps) true
    let m := oneReturnEvent p (fun a=>om a=true)
    let x := fun a=>forecast p pre om (pre a)
    let w := fun z : A×A=>p z.1*p z.2
    let t := fun r=>commonLaw w rec defaultPair r
    (2*q*ell)^3/(1-m^2)^2 ≤
      (∑ r,(if T r then commonMass w rec r else 0)*
          returnRectangle (t r) (fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z))
    ∧ (∑ r,commonMass w rec r*
          returnRectangle (t r) (fun (j : Fin 3) z=>if j=0 then markedOmission eps U x om z else marked eps U x z))
       ≤2*q*leak := by
  classical
  dsimp only
  let x := fun a=>forecast p pre om (pre a)
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have M := original_single_marked_masses p eps U x om
  rcases M with ⟨M,L⟩
  have B (band : ℝ→Prop) (b : Bool) :
      oneReturnEvent p (fun a=>band (x a) ∧ om a=b)=bandMoment p pre om band b :=
    physical_forecast_band p p0 pre om band b
  rw [B,B] at M
  rw [B,B] at L
  have G : oneReturnEvent w (fun z=>T (rec z)=true)=
      1-(oneReturnEvent p (fun a=>om a=true))^2 := by
    simp_rw [literal_union_bit]
    exact literal_union_presence_mass p p1 om
  have H : (fun z=>T (rec z)=true ∧ highSole eps U x om z)=highSole eps U x om := by
    funext z
    apply propext
    constructor
    · exact And.right
    · intro S
      refine ⟨?_,S⟩
      rw [literal_union_bit]
      rcases S with ⟨⟨_,J⟩,⟨_,K⟩⟩|⟨⟨_,J⟩,⟨_,K⟩⟩ <;> simp [J,K]
  have E := gated_three_return_cubic w W0 W1 rec defaultPair T
        (highSole eps U x om) (markedSplit eps U x om) (highSole_subset_split eps U x om)
  dsimp only at E
  rw [G,H,M] at E
  have V := marked_three_return_leak w W0 W1 rec defaultPair (markedOmission eps U x om) (marked eps U x)
  rw [L] at V
  exact ⟨E,V⟩

end FranklV22YZExteriorActualMarkedMoments
#print axioms FranklV22YZExteriorActualMarkedMoments.actual_original_marked_moments
