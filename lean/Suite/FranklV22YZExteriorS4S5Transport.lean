import Suite.FranklV22YZExteriorS4IStarLikelihoodPhysical
import Suite.FranklV22YZExteriorS5ActualOrientationIntegrated

namespace FranklV22YZExteriorS4S5Transport
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical

variable {Ω J B : Type*} [Fintype Ω] [Fintype J] [Fintype B]

theorem sum_restrict_weight (S : Ω→Prop) [DecidablePred S] (w : Ω→ℝ)
    (Z : ∀ z,¬S z→w z=0) (f : Ω→ℝ) :
    (∑ z : Subtype S,w z.val*f z.val)=∑ z,w z*f z := by
  have F : (∑ z∈univ.filter S,w z*f z) = ∑ z : Subtype S,w z.val*f z.val :=
    Finset.sum_subtype (p:=S) (univ.filter S) (fun _=>by simp) (fun z=>w z*f z)
  rw [←F]
  apply sum_subset (filter_subset _ _)
  intro z _ E
  rw [Z z (by simpa using E),zero_mul]

theorem actual_restrict_mass (S : Ω→Prop) [DecidablePred S] (w : Ω→ℝ)
    (Z : ∀ z,¬S z→w z=0) (obs : Ω→J) (j : J) :
    commonMass (fun z : Subtype S=>w z.val) (fun z=>obs z.val) j = commonMass w obs j := by
  unfold commonMass commonJoint
  have h := sum_restrict_weight S w Z (fun z=>if obs z=j then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem actual_restrict_posterior_event (S : Ω→Prop) [DecidablePred S] (w : Ω→ℝ)
    (Z : ∀ z,¬S z→w z=0) (obs : Ω→J) (j : J)
    (M : commonMass w obs j ≠ 0) (d : Subtype S) (E : Ω→Prop) :
    oneReturnEvent (commonLaw (fun z : Subtype S=>w z.val) (fun z=>obs z.val) d j)
      (fun z=>E z.val) = oneReturnEvent (commonLaw w obs d.val j) E := by
  unfold oneReturnEvent commonLaw
  rw [actual_restrict_mass S w Z obs j]
  simp only [if_neg M, commonJoint]
  have h := sum_restrict_weight S w Z (fun z=>if E z then
    if obs z=j then (commonMass w obs j)⁻¹ else 0 else 0)
  simp only [mul_ite,mul_zero,div_eq_mul_inv,ite_mul,zero_mul]
  simp only [mul_ite,mul_zero] at h
  exact h

theorem actual_restrict_posterior_category (S : Ω→Prop) [DecidablePred S] (w : Ω→ℝ)
    (Z : ∀ z,¬S z→w z=0) (obs : Ω→J) (j : J)
    (M : commonMass w obs j ≠ 0) (d : Subtype S) (cat : Ω→B) :
    categoryLaw (fun z : Subtype S=>w z.val) (fun z=>obs z.val) d (fun z=>cat z.val) j =
    push cat (commonLaw w obs d.val j) := by
  funext b
  unfold categoryLaw
  rw [actual_restrict_posterior_event S w Z obs j M d (fun z=>cat z=b)]
  unfold push oneReturnEvent
  rw [Finset.sum_filter]

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.actual_restrict_posterior_category
