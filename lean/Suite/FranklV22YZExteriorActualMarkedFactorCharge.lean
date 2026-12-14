import Suite.FranklV22YZExteriorActualMarkedReferenceLaw
import Suite.FranklV22YZExteriorActualSingleOverflowBudget

namespace FranklV22YZExteriorActualMarkedFactorCharge
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedReferenceLaw FranklV22YZExteriorActualSingleOverflowBudget
open FranklV22YZExteriorPosting
open FranklV22YZExteriorActualMarkedSingleReturn (high low)
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZLateS30RawPayments (countReceiptInfo)
open scoped BigOperators
open Classical
variable {A P F : Type*} [Fintype A] [Fintype P] [Fintype F]

def nextPair (om : A→Bool) (z : A×A) : Bool×Bool := (om z.1,om z.2)

def markRead (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ) (c : P×P×Bool) : Prop :=
  c.2.2=true ∧ ((high eps U (forecast p pre om c.1) ∧ low eps (forecast p pre om c.2.1)) ∨
                (low eps (forecast p pre om c.1) ∧ high eps U (forecast p pre om c.2.1)))

def refEvent (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ) (split : Bool)
    (c : P×P×Bool) (b : Bool×Bool) : Prop := by
  classical
  exact if split then b.1≠b.2 else
    if high eps U (forecast p pre om c.1) then b.1=true ∧ b.2=false
    else b.1=false ∧ b.2=true

noncomputable def refCap (eps U : ℝ) (split : Bool) : ℝ :=
  if split then splitGivenUnion U eps else U

theorem actual_marked_own_reference_cap (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (pre : A→P) (om : A→Bool) (d : A×A) (eps U : ℝ) (E1 : eps<1) (U1 : U<1)
    (split : Bool) (c : P×P×Bool) (M : markRead p pre om eps U c)
    (C0 : 0<commonMass (fun z=>p z.1*p z.2) (ownUnionReceipt pre om) c) :
    oneReturnEvent (commonLaw (fun z=>p z.1*p z.2) (ownUnionReceipt pre om) d c)
      (fun a=>refEvent p pre om eps U split c (nextPair om a)) ≤ refCap eps U split := by
  classical
  rcases c with ⟨l,r,b⟩
  obtain ⟨H,M⟩ := M
  change b=true at H
  subst b
  let x := forecast p pre om l
  let y := forecast p pre om r
  have X0 : 0≤x := (forecast_domain p pre om l p0).1
  have Y0 : 0≤y := (forecast_domain p pre om r p0).1
  have J := actual_original_own_union_reference p p0 pre om d l r C0
  dsimp only at J
  change (high eps U x ∧ low eps y) ∨ (low eps x ∧ high eps U y) at M
  cases split
  · rcases M with ⟨HX,LY⟩|⟨LX,HY⟩
    · have H := actual_high_sole_reference_bound ⟨X0,HX.2⟩ LY U1.le E1
      simpa [refEvent,refCap,nextPair,show high eps U (forecast p pre om l) from HX,J.1] using H.1.trans H.2
    · have N : ¬ high eps U (forecast p pre om l) := fun W=> (not_lt_of_ge LX.2) W.1
      have H := actual_high_sole_reference_bound ⟨Y0,HY.2⟩ LX U1.le E1
      have S : 1-y*x=1-x*y := by ring
      simpa [refEvent,refCap,nextPair,N,J.2.2,x,y,mul_comm] using H.1.trans H.2
  · rcases M with ⟨HX,LY⟩|⟨LX,HY⟩
    · have H := actual_split_reference_bound ⟨X0,HX.2⟩ LY U1 E1
      simpa [refEvent,refCap,nextPair,J.2.1,x,y] using H
    · have H := actual_split_reference_bound ⟨Y0,HY.2⟩ LX U1 E1
      have S : splitGivenUnion y x=splitGivenUnion x y := by
        unfold splitGivenUnion
        rw [mul_comm y x, add_comm y x]
        congr 1 <;> ring
      rw [S] at H
      simpa [refEvent,refCap,nextPair,J.2.1,x,y] using H

theorem nested_common_mass_mono {S C : Type*} [Fintype S] (p : S→ℝ) (p0 : ∀ a,0≤p a)
    (coarse : S→C) (fine : S→F) (down : F→C) (D : ∀ a,coarse a=down (fine a)) (f : F) :
    commonMass p fine f≤commonMass p coarse (down f) := by
  classical
  unfold commonMass
  apply sum_le_sum
  intro a _
  by_cases H : fine a=f
  · have J : coarse a=down f := by rw [D,H]
    simp [commonJoint,H,J]
  · by_cases J : coarse a=down f <;> simp [commonJoint,H,J,p0 a]

/-- Actual marked high-sole or split factor, on the original pair law and a
true refinement of its own-predecessor plus union cell. The reference cap
is a consequence of marking, not an assumed conditional forecast. -/
theorem actual_marked_factor_paid (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (om : A→Bool) (d : A×A) (fine : A×A→F) (down : F→P×P×Bool)
    (D : ∀ a,ownUnionReceipt pre om a=down (fine a))
    (δ : F→ℝ) (δ0 : ∀ f,0≤δ f) (δ1 : ∀ f,δ f≤1)
    (eps U cap : ℝ) (E1 : eps<1) (U1 : U<1) (C1 : cap<1) (split : Bool)
    (R0 : (1/2:ℝ)≤refCap eps U split) (R1 : refCap eps U split<cap)
    (active : ∀ f,0<δ f → markRead p pre om eps U (down f)) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let ref := refCap eps U split
    (2*(cap-ref)/(ref*(1-ref))) *
      (∑ f,commonMass w fine f * (δ f*
        max 0 (oneReturnEvent (commonLaw w fine d f)
                 (fun a=>refEvent p pre om eps U split (down f) (nextPair om a))-cap))) ≤
      countReceiptInfo (commonMass w fine) (categoryLaw w fine d (nextPair om))
            (fun f=>categoryLaw w (ownUnionReceipt pre om) d (nextPair om) (down f)) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 : ∑ z,w z=1 := by
    change (∑ z : A×A,p z.1*p z.2)=1
    rw [Fintype.sum_prod_type]
    simp [←mul_sum,p1]
  refine actual_gated_single_overflow_paid w W0 W1 (ownUnionReceipt pre om) fine down D d
    (nextPair om) (refEvent p pre om eps U split) δ δ0 δ1 cap (refCap eps U split) C1 R0 R1 ?_
  intro f F0 M
  have C0 := M.trans_le (nested_common_mass_mono w W0 (ownUnionReceipt pre om) fine down D f)
  exact actual_marked_own_reference_cap p p0 pre om d eps U E1 U1 split (down f) (active f F0) C0

end FranklV22YZExteriorActualMarkedFactorCharge
#print axioms FranklV22YZExteriorActualMarkedFactorCharge.actual_marked_factor_paid
