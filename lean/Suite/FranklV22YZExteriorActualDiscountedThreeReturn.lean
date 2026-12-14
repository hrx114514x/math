import Suite.FranklV22YZExteriorActualMarkedFactorCharge

namespace FranklV22YZExteriorActualDiscountedThreeReturn
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg event_le_one)
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

/-- The three observed returns are actual draws from the common receipt law.
Exact marginal after restricting the other two to an own-history mark. -/
theorem actual_three_return_weighted_marginal (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A→R) (own : A→J) (d : A) (marked : J→Prop)
    (g : R×J→ℝ) :
    let q := commonLaw p receipt d
    let μ := commonMass p receipt
    let markMass := fun r=>oneReturnEvent (q r) (fun a=>marked (own a))
    let δ := fun f : R×J=> if marked f.2 then (markMass f.1)^2 else 0
    (∑ r,μ r*(∑ a,∑ b,∑ c,
       if marked (own a) ∧ marked (own b) ∧ marked (own c)
       then q r a*q r b*q r c*g (r,own a) else 0)) =
    ∑ f,commonMass p (fun a=>(receipt a,own a)) f*δ f*g f := by
  classical
  dsimp only
  let q := commonLaw p receipt d
  let μ := commonMass p receipt
  let markMass := fun r=>oneReturnEvent (q r) (fun a=>marked (own a))
  let sel := fun r j=>if marked j then (markMass r)^2 else 0
  have F := (common_law_exact_factor p receipt d p0 p1).2.2.2.2.1
  have Evt (r : R) (a b c : A) :
      (if marked (own a) ∧ marked (own b) ∧ marked (own c)
       then q r a*q r b*q r c*g (r,own a) else 0) =
      (if marked (own a) then q r a*g (r,own a) else 0) *
        (if marked (own b) then q r b else 0) *
        (if marked (own c) then q r c else 0) := by
    by_cases A : marked (own a) <;> by_cases B : marked (own b) <;>
      by_cases C : marked (own c) <;> simp [A,B,C] <;> ring
  have T (r : R) (a : A) :
      (∑ b,∑ c,(if marked (own a) then q r a*g (r,own a) else 0) *
        (if marked (own b) then q r b else 0) *
        (if marked (own c) then q r c else 0)) = q r a*sel r (own a)*g (r,own a) := by
    simp_rw [←mul_sum]
    by_cases E : marked (own a)
    · simp only [E,if_true,sel]
      simp_rw [mul_comm (q r a*g (r,own a)*_),←mul_assoc,←mul_sum]
      unfold markMass oneReturnEvent
      ring
    · simp [E,sel]
  change (∑ r,μ r*(∑ a,∑ b,∑ c,if marked (own a) ∧ marked (own b) ∧ marked (own c)
         then q r a*q r b*q r c*g (r,own a) else 0)) =
      ∑ f,commonMass p (fun a=>(receipt a,own a)) f*sel f.1 f.2*g f
  simp_rw [Evt,T,mul_sum]
  dsimp only [μ,q]
  simp_rw [←mul_assoc,F,commonMass,commonJoint]
  have E (r : R) (a : A) :
      ((if receipt a=r then p a else 0)*sel r (own a))*g (r,own a) =
        if receipt a=r then p a*sel r (own a)*g (r,own a) else 0 := by
    by_cases J : receipt a=r <;> simp [J]
  simp_rw [E]
  rw [sum_comm]
  conv_rhs =>
    simp only [sum_mul]
    rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (receipt a),sum_eq_single (receipt a,own a)]
  · simp
  · intro f _ H
    simp [Ne.symm H]
  · simp
  · intro r _ H
    simp [Ne.symm H]
  · simp

theorem literal_mark_discount_unit (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A→R) (own : A→J) (d : A) (marked : J→Prop) (r : R) (j : J) :
    (if marked j then (oneReturnEvent (commonLaw p receipt d r) (fun a=>marked (own a)))^2 else 0)
        ∈Set.Icc (0:ℝ) 1 := by
  have L0 := (common_law_exact_factor p receipt d p0 p1).2.2.1 r
  have L1 := (common_law_exact_factor p receipt d p0 p1).2.2.2.1 r
  have M0 := event_nonneg _ L0 (fun a=>marked (own a))
  have M1 := event_le_one _ L0 L1 (fun a=>marked (own a))
  by_cases E : marked j
  · exact if_pos E ▸ ⟨sq_nonneg _,pow_le_one₀ M0 M1⟩
  · simp [E]

end FranklV22YZExteriorActualDiscountedThreeReturn
#print axioms FranklV22YZExteriorActualDiscountedThreeReturn.actual_three_return_weighted_marginal
