import Suite.FranklV22YZExteriorS5ActualOrientationCounting
import Suite.FranklV22YZExteriorActualMarkedMoments

namespace FranklV22YZExteriorS5ActualOrientationMoments
open Finset Set Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorActualMarkedMoments
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

def soleLeft (om : A→Bool) (z : A×A) : Prop := om z.1=true ∧ om z.2=false
def soleRight (om : A→Bool) (z : A×A) : Prop := om z.1=false ∧ om z.2=true
def split (om : A→Bool) (z : A×A) : Prop := om z.1≠om z.2

noncomputable def splitMean (q : A×A→ℝ) (hist : A×A→J) (d : A×A) (om : A→Bool) :=
  ∑ h,commonMass q hist h*(
    oneReturnEvent (commonLaw q hist d h) (soleLeft om)+
    oneReturnEvent (commonLaw q hist d h) (soleRight om))

noncomputable def gramMean (q : A×A→ℝ) (hist : A×A→J) (d : A×A) (om : A→Bool) :=
  ∑ h,commonMass q hist h*√(
    oneReturnEvent (commonLaw q hist d h) (soleLeft om)*
    oneReturnEvent (commonLaw q hist d h) (soleRight om))

theorem split_eq_two_soles (p : A×A→ℝ) (om : A→Bool) :
    oneReturnEvent p (split om)=oneReturnEvent p (soleLeft om)+oneReturnEvent p (soleRight om) := by
  have D (z : A×A) : soleLeft om z→soleRight om z→False := by
    intro L R
    exact Bool.noConfusion (L.1.symm.trans R.1)
  have T : split om=(fun z=>soleLeft om z∨soleRight om z) := by
    funext z
    apply propext
    cases L : om z.1 <;> cases R : om z.2 <;> simp [split,soleLeft,soleRight,L,R]
  rw [T]
  exact event_disjoint_add _ _ _ D

theorem actual_splitMean_eq (q : A×A→ℝ) (q0 : ∀ a,0≤q a) (q1 : ∑ a,q a=1)
    (hist : A×A→J) (d : A×A) (om : A→Bool) :
    splitMean q hist d om=oneReturnEvent q (split om) := by
  unfold splitMean
  simp_rw [←split_eq_two_soles]
  exact event_tower q q0 q1 hist d _

theorem actual_orientation_gram_le_split (q : A×A→ℝ) (q0 : ∀ a,0≤q a) (q1 : ∑ a,q a=1)
    (hist : A×A→J) (d : A×A) (om : A→Bool) :
    0≤gramMean q hist d om ∧
      2*gramMean q hist d om≤splitMean q hist d om ∧ splitMean q hist d om≤1 := by
  have Q := common_law_exact_factor q hist d q0 q1
  have G (h : J) : 2*√(
      oneReturnEvent (commonLaw q hist d h) (soleLeft om)*
      oneReturnEvent (commonLaw q hist d h) (soleRight om))≤
      oneReturnEvent (commonLaw q hist d h) (soleLeft om)+
      oneReturnEvent (commonLaw q hist d h) (soleRight om) := by
    let x := oneReturnEvent (commonLaw q hist d h) (soleLeft om)
    let y := oneReturnEvent (commonLaw q hist d h) (soleRight om)
    change 2*√(x*y)≤x+y
    have X : 0≤x := event_nonneg _ (Q.2.2.1 h) _
    have Y : 0≤y := event_nonneg _ (Q.2.2.1 h) _
    rw [sqrt_mul X]
    nlinarith only [sq_nonneg (√x-√y),sq_sqrt X,sq_sqrt Y]
  refine ⟨sum_nonneg (fun h _=>mul_nonneg (Q.1 h) (sqrt_nonneg _)),?_,?_⟩
  · unfold gramMean splitMean
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (G h) (Q.1 h)
  · rw [actual_splitMean_eq q q0 q1 hist d]
    exact event_le_one q q0 q1 _

theorem actual_pair_split_mass (p : A→ℝ) (p1 : ∑ a,p a=1) (om : A→Bool) :
    oneReturnEvent (fun z : A×A=>p z.1*p z.2) (split om)=
      2*(oneReturnEvent p (fun a=>om a=true))*(1-oneReturnEvent p (fun a=>om a=true)) := by
  classical
  have M : oneReturnEvent p (fun a=>om a=true)+oneReturnEvent p (fun a=>om a=false)=1 := by
    have H := event_disjoint_add p (fun a=>om a=true) (fun a=>om a=false)
      (fun a L R=>Bool.noConfusion (L.symm.trans R))
    have E : (fun a=>om a=true ∨ om a=false)=(fun _=>True) := by
      funext a
      cases J : om a <;> simp [J]
    rw [E] at H
    simpa [oneReturnEvent,p1] using H.symm
  rw [split_eq_two_soles]
  unfold soleLeft soleRight
  rw [event_prod p (fun a=>om a=true) (fun a=>om a=false),
    event_prod p (fun a=>om a=false) (fun a=>om a=true)]
  rw [show oneReturnEvent p (fun a=>om a=false)=1-oneReturnEvent p (fun a=>om a=true) by linarith only [M]]
  ring

/-- The actual original denominator mass k+2b*, with p_i and k_i both
from independent original arms. The same true receipt and own histories
are used to compute the unmodified split and geometric-mean values. -/
theorem actual_original_dispersion_denominator
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (om : A→Bool) (T : R→Bool)
    (G : ∀ a,T (receipt a)= !(om a.1 && om a.2)) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let u := oneReturnEvent p (fun a=>om a=true)
    let rMass := fun r=>if T r then commonMass w receipt r else 0
    let q := commonLaw w receipt d
    let s := fun r=>splitMean (q r) hist d om
    let g := fun r=>gramMean (q r) hist d om
    (∑ r,rMass r)=1-u^2 ∧
    (∀ r,0≤g r ∧ 2*g r≤s r ∧ s r≤1) ∧
    (∑ r,rMass r*(1-s r+2*g r))=(1-u)^2+2*(∑ r,rMass r*g r) := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let u := oneReturnEvent p (fun a=>om a=true)
  let rMass := fun r=>if T r then commonMass w receipt r else 0
  let q := commonLaw w receipt d
  let s := fun r=>splitMean (q r) hist d om
  let g := fun r=>gramMean (q r) hist d om
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have L := common_law_exact_factor w receipt d W0 W1
  have PM : (∑ r,rMass r)=1-u^2 := by
    unfold rMass
    rw [gated_receipt_mass w W0 W1 receipt d T]
    simp_rw [G]
    exact literal_union_presence_mass p p1 om
  have S (r : R) : s r=oneReturnEvent (q r) (split om) :=
    actual_splitMean_eq _ (L.2.2.1 r) (L.2.2.2.1 r) hist d om
  have SM : (∑ r,rMass r*s r)=2*u*(1-u) := by
    simp_rw [S]
    unfold rMass q
    rw [gated_event_tower w W0 W1 receipt d T (split om)]
    have J : (fun z=>T (receipt z)=true∧split om z)=split om := by
      funext z
      apply propext
      rw [G]
      cases A : om z.1 <;> cases B : om z.2 <;> simp [A,B,split]
    rw [J]
    exact actual_pair_split_mass p p1 om
  refine ⟨PM,fun r=>actual_orientation_gram_le_split _ (L.2.2.1 r) (L.2.2.2.1 r) hist d om,?_⟩
  change (∑ r,rMass r*(1-s r+2*g r))=(1-u)^2+2*(∑ r,rMass r*g r)
  have Q : (∑ r,rMass r*(1-s r+2*g r)) =
      (∑ r,rMass r)-(∑ r,rMass r*s r)+2*(∑ r,rMass r*g r) := by
    simp_rw [mul_add,mul_sub,mul_one,mul_left_comm _ (2:ℝ),sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [Q,PM,SM]
  ring

end FranklV22YZExteriorS5ActualOrientationMoments
#print axioms FranklV22YZExteriorS5ActualOrientationMoments.actual_original_dispersion_denominator
