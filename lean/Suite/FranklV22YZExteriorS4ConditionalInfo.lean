import Suite.FranklV22YZExteriorLiteralConditionalCategory
import Suite.FranklV22YZReceiptFuture

namespace FranklV22YZExteriorS4ConditionalInfo
open Finset Real FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZLateS30RawPayments (countReceiptInfo finiteKL)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω A B K : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype K] [DecidableEq A] [DecidableEq B] [DecidableEq K]

theorem expected_log_conditional_forecast (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (obs : Ω→A) (d : Ω) (cat : Ω→K) :
    E p (fun z=>log (categoryLaw p obs d cat (obs z) (cat z)))=-hc p cat obs := by
  classical
  have P (z : Ω) (Z : 0<p z) : 0<commonMass p obs (obs z) :=
    common_receipt_mass_positive_of_witness p p0 obs z Z
  have F (z : Ω) (Z : 0<p z) :
      categoryLaw p obs d cat (obs z) (cat z)=push (pair obs cat) p (pair obs cat z)/push obs p (obs z) := by
    unfold categoryLaw oneReturnEvent
    have U : push (pair obs cat) p (pair obs cat z) =
        ∑ x,if pair obs cat x=pair obs cat z then p x else 0 := by
      unfold push
      rw [sum_filter]
    rw [U,sum_div]
    apply sum_congr rfl
    intro x _
    have M : push obs p (obs z)=commonMass p obs (obs z) := by
      unfold push commonMass commonJoint
      rw [sum_filter]
      apply sum_congr rfl
      intro z' _
      by_cases J : obs z'=obs z <;> simp [J]
    have H : (pair obs cat x=pair obs cat z) ↔ obs x=obs z ∧ cat x=cat z := by simp [pair]
    rw [M]
    by_cases J : obs x=obs z <;> by_cases V : cat x=cat z <;>
      simp [J,V,H,commonLaw,commonJoint,(P z Z).ne']
  have QJ (z : Ω) (Z : 0<p z) : 0<push (pair obs cat) p (pair obs cat z) := by
    unfold push
    exact Z.trans_le (single_le_sum (fun i _=>p0 i) (by simp))
  have QM (z : Ω) (Z : 0<p z) : 0<push obs p (obs z) := by
    unfold push
    exact Z.trans_le (single_le_sum (fun i _=>p0 i) (by simp))
  have E' : E p (fun z=>log (categoryLaw p obs d cat (obs z) (cat z))) =
      E p (fun z=>log (push (pair obs cat) p (pair obs cat z)))-E p (fun z=>log (push obs p (obs z))) := by
    unfold E
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (p0 z) with Z|Z
    · simp [←Z]
    · dsimp only
      have C : log (push (pair obs cat) p (pair obs cat z)/push obs p (obs z)) =
          log (push (pair obs cat) p (pair obs cat z))-log (push obs p (obs z)) :=
        log_div (QJ z Z).ne' (QM z Z).ne'
      rw [F z Z,C,mul_sub]
  rw [E']
  unfold FranklV22YZReceiptFuture.cond hObs H
  rw [push_exp,push_exp]
  let X := E p (fun z=>log (push (pair obs cat) p (pair obs cat z)))
  let Y := E p (fun z=>log (push obs p (obs z)))
  change X-Y= -(-X- -Y)
  ring

theorem actual_nested_conditional_KL_entropy_gap (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (coarse : Ω→A) (fine : Ω→B) (down : B→A)
    (D : ∀ z,coarse z=down (fine z)) (d : Ω) (cat : Ω→K) :
    countReceiptInfo (commonMass p fine) (categoryLaw p fine d cat)
      (fun b=>categoryLaw p coarse d cat (down b)) =
      hc p cat coarse-hc p cat fine := by
  classical
  let P := categoryLaw p fine d cat
  let Q := fun b=>categoryLaw p coarse d cat (down b)
  let f := fun b k=>log (P b k)-log (Q b k)
  have J (b : B) : (∑ k,P b k*f b k)=
      ∑ z,commonLaw p fine d b z*f b (cat z) := by
    unfold P categoryLaw oneReturnEvent
    simp_rw [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    simp
  have M (b : B) : commonMass p fine b*(∑ k,P b k*f b k)=
      ∑ z,commonJoint p fine b z*f b (cat z) := by
    rw [J,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [←mul_assoc,(common_law_exact_factor p fine d p0 p1).2.2.2.2.1]
  change (∑ b,commonMass p fine b*(∑ k,P b k*f b k))=_
  simp_rw [M]
  rw [sum_comm]
  have C (z : Ω) : (∑ b,commonJoint p fine b z*f b (cat z))=p z*f (fine z) (cat z) := by
    rw [sum_eq_single (fine z)]
    · simp [commonJoint]
    · intro b _ J
      simp [commonJoint,J.symm]
    · simp
  simp_rw [C,f,Q,P,←D]
  simp_rw [mul_sub,sum_sub_distrib]
  change E p _-E p _=_
  rw [expected_log_conditional_forecast p p0 p1 fine d cat,
    expected_log_conditional_forecast p p0 p1 coarse d cat]
  ring

end FranklV22YZExteriorS4ConditionalInfo
#print axioms FranklV22YZExteriorS4ConditionalInfo.actual_nested_conditional_KL_entropy_gap
