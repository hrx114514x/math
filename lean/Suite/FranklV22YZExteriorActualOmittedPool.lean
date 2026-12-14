import Suite.FranklV22YZExteriorActualOneActive

namespace FranklV22YZExteriorActualOneActive
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22ThreeCopyFairReturns FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
variable {A : Type*} [Fintype A]

/-- Exterior site whose bit in the actual receipt is present. A return can
omit its first arm's bit only on the split branch; by swap it has half the
mass of that branch. No conditioning on the individual returned histories. -/
theorem actual_exterior_omission_is_half_split {m n : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (defaultPair : A×A) (H : A→Fin m→Bool) (X : A→Fin n→Bool)
    (i : Fin n) (r : (Fin m→ℕ) × (Fin n→Bool)) (ri : r.2 i=true)
    (r0 : 0 < commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) r) :
    let q := commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair r
    oneReturnEvent q (fun z=>X z.1 i=false) =
      oneReturnEvent q (fun z=>X z.1 i≠X z.2 i)/2 := by
  classical
  let L : A×A→ℝ := fun z=>p z.1*p z.2
  let rcpt := actualCountUnionReceipt H X
  let q := commonLaw L rcpt defaultPair r
  let on : A→Bool := fun a=>X a i
  have q0 (z : A×A) : 0≤q z := by
    by_cases Z : rcpt z=r
    · simpa [q,commonLaw,commonJoint,show commonMass L rcpt r ≠ 0 from r0.ne',Z] using
        (div_nonneg (mul_nonneg (p0 z.1) (p0 z.2)) r0.le)
    · simp [q,commonLaw,commonJoint,show commonMass L rcpt r ≠ 0 from r0.ne',Z]
  change oneReturnEvent q (fun z=>on z.1=false) = _
  have E : oneReturnEvent q (fun z=>on z.1=false) = oneReturnEvent q (second_active on) := by
    unfold oneReturnEvent
    apply sum_congr rfl
    intro z _
    by_cases Z : rcpt z=r
    · have U := congrFun (congrArg Prod.snd Z) i
      change (on z.1 || on z.2)=r.2 i at U
      rw [ri] at U
      unfold second_active
      cases F : on z.1 <;> cases G : on z.2 <;> simp_all
    · have Q : q z=0 := by
        simp [q,commonLaw,commonJoint,show commonMass L rcpt r ≠ 0 from r0.ne',Z]
      simp [Q]
  rw [E]
  let S := oneReturnEvent q (fun z=>on z.1≠on z.2)
  change oneReturnEvent q (second_active on) = S/2
  have bounds : 0 ≤ oneReturnEvent q (second_active on) ∧ oneReturnEvent q (second_active on) ≤ S := by
    unfold oneReturnEvent S
    constructor
    · apply sum_nonneg
      intro z _
      split <;> simp [q0 z]
    · apply sum_le_sum
      intro z _
      unfold second_active
      cases F : on z.1 <;> cases G : on z.2 <;> simp [F,G,q0 z]
  by_cases S0 : 0<S
  · have Q := actual_iid_one_active_orientation p defaultPair H X on r r0 S0
    change oneReturnEvent q (second_active on) / S=1/2 at Q
    have R := (div_eq_iff S0.ne').mp Q
    linarith
  · have SZ : S=0 := le_antisymm (le_of_not_gt S0) (bounds.1.trans bounds.2)
    rw [SZ,zero_div]
    exact le_antisymm (bounds.2.trans_eq SZ) bounds.1

/-- Cubic and quadratic omitted-pool masses in the actual common-receipt law
are the powers of half the realized split mass, not powers of a forecast
conditioned on only one arm's history. -/
theorem actual_exterior_omitted_pool_of_present_receipt {m n : ℕ} (k : ℕ)
    (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (defaultPair : A×A) (H : A→Fin m→Bool) (X : A→Fin n→Bool)
    (i : Fin n) (r : (Fin m→ℕ) × (Fin n→Bool)) (ri : r.2 i=true)
    (r0 : 0 < commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) r) :
    let q := commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair r
    returnRectangle (k:=k) q (fun _ z=>X z.1 i=false) =
      (oneReturnEvent q (fun z=>X z.1 i≠X z.2 i)/2)^k := by
  dsimp only
  rw [return_rectangle_factor]
  simp_rw [actual_exterior_omission_is_half_split p p0 defaultPair H X i r ri r0]
  simp only [prod_const,card_univ,Fintype.card_fin]
end FranklV22YZExteriorActualOneActive
#print axioms FranklV22YZExteriorActualOneActive.actual_exterior_omission_is_half_split
#print axioms FranklV22YZExteriorActualOneActive.actual_exterior_omitted_pool_of_present_receipt

