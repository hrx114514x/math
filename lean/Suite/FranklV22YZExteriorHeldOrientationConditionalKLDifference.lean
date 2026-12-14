import Suite.FranklV22YZActualSharpConditional
import Suite.FranklV22YZExteriorHeldOrientationReference

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZActualSharpConditional
open scoped BigOperators
open Classical
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem commonMass_eq_push (p : A→ℝ) (f : A→B) (v : B) :
    commonMass p f v=push f p v := by
  unfold commonMass commonJoint push
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases E : f z=v <;> simp [E]

/-- The weighted divergence in the exact fibres is the difference of the
full input divergence and its true count-word divergence. -/
theorem held_conditional_KL_as_difference (f : A→B) (p q : A→ℝ) (d : A)
    (P : ∀ a,0≤p a) (Q : ∀ a,0≤q a) (S : ∀ a,0<p a→0<q a) :
    (∑ v,commonMass p f v*KL (commonLaw p f d v) (commonLaw q f d v)) =
      KL p q-KL (push f p) (push f q) := by
  rw [←conditionalKL_chain f p q P Q S]
  unfold conditionalKL
  have T (v : B) (a : A) : commonMass p f v*
      (commonLaw p f d v a*(log (commonLaw p f d v a)-log (commonLaw q f d v a))) =
      (if f a=v then p a*(log (p a/push f p v)-log (q a/push f q v)) else 0) := by
    rcases eq_or_lt_of_le (P a) with Z|Z
    · by_cases E : f a=v
      · by_cases M : commonMass p f v=0
        · simp [M,E,←Z]
        · simp [commonLaw,commonJoint,M,E,←Z]
      · by_cases M : commonMass p f v=0
        · simp [M,E]
        · simp [commonLaw,commonJoint,M,E]
    · by_cases E : f a=v
      · have Mp : 0<commonMass p f v := by
          rw [commonMass_eq_push]
          exact Z.trans_le (single_le_sum (fun z _=>P z) (by simp [E]))
        have Mq : 0<commonMass q f v := by
          rw [commonMass_eq_push]
          exact (S a Z).trans_le (single_le_sum (fun z _=>Q z) (by simp [E]))
        unfold commonLaw commonJoint
        simp only [if_neg Mp.ne',if_neg Mq.ne',if_pos E]
        rw [←mul_assoc,mul_comm (commonMass p f v),div_mul_cancel₀ _ Mp.ne',commonMass_eq_push,commonMass_eq_push]
      · by_cases M : commonMass p f v=0
        · simp [M,E]
        · simp [commonLaw,commonJoint,M,E]
  unfold KL
  simp_rw [mul_sum,T]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (f a)]
  · simp
  · intro v _ E
    simp [E.symm]
  · simp

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.held_conditional_KL_as_difference
