import Suite.FranklV22YZExteriorS4RawREntropy
import Suite.FranklV22ThreeCopyTensorKL

namespace FranklV22YZExteriorS4ConditionalInfo
open Finset Real FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω A K : Type*} [Fintype Ω] [Fintype A] [Fintype K] [DecidableEq A] [DecidableEq K]

theorem conditional_entropy_as_weighted_posterior (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (obs : Ω→A) (d : Ω) (cat : Ω→K) :
    hc p cat obs = ∑ c,commonMass p obs c*H (categoryLaw p obs d cat c) := by
  classical
  let P := categoryLaw p obs d cat
  let f := fun c k=>log (P c k)
  have J (c : A) : (∑ k,P c k*f c k)=
      ∑ z,commonLaw p obs d c z*f c (cat z) := by
    unfold P categoryLaw oneReturnEvent
    simp_rw [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    simp
  have M (c : A) : commonMass p obs c*(∑ k,P c k*f c k)=
      ∑ z,commonJoint p obs c z*f c (cat z) := by
    rw [J,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [←mul_assoc,(common_law_exact_factor p obs d p0 p1).2.2.2.2.1]
  change _ = ∑ c,commonMass p obs c * -(∑ k,P c k*f c k)
  simp_rw [mul_neg,M]
  rw [sum_neg_distrib,sum_comm]
  have C (z : Ω) : (∑ c,commonJoint p obs c z*f c (cat z))=p z*f (obs z) (cat z) := by
    rw [sum_eq_single (obs z)]
    · simp [commonJoint]
    · intro c _ J
      simp [commonJoint,J.symm]
    · simp
  simp_rw [C]
  change _ = -E p (fun z=>log (categoryLaw p obs d cat (obs z) (cat z)))
  rw [expected_log_conditional_forecast p p0 p1 obs d cat,neg_neg]

end FranklV22YZExteriorS4ConditionalInfo

namespace FranklV22YZExteriorS4JPre
open Finset FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorS4ConditionalInfo
open FranklV22ThreeCopyTensorKL
open scoped BigOperators
open Classical
variable {Ω A J K : Type*} [Fintype Ω] [Fintype A] [Fintype J] [Fintype K]
  [DecidableEq A] [DecidableEq J] [DecidableEq K]

theorem actual_conditional_TC_nonnegative (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (obs : Ω→A) (d : Ω) (X : Ω→J→K) :
    0≤conditionalTC p X obs := by
  unfold conditionalTC
  simp_rw [conditional_entropy_as_weighted_posterior p p0 p1 obs d]
  rw [sum_comm]
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro c _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((common_law_exact_factor p obs d p0 p1).1 c)
  have P0 (j : J→K) : 0≤categoryLaw p obs d X c j :=
    FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _
      ((common_law_exact_factor p obs d p0 p1).2.2.1 c) _
  have P1 := categoryLaw_normalized p p0 p1 obs d X c
  have M (j : J) : marginal (categoryLaw p obs d X c) j =
      categoryLaw p obs d (fun z=>X z j) c := push_category_law p obs d X c (fun s=>s j)
  have V := tensor_entropy_subadditive (categoryLaw p obs d X c) P0 P1
  rw [←show H (categoryLaw p obs d X c)=
      ∑ q,FranklV10Coupling.entropyTerm (categoryLaw p obs d X c q) by
        unfold H E FranklV10Coupling.entropyTerm; rw [sum_neg_distrib]] at V
  simp_rw [M] at V
  exact V.trans_eq (sum_congr rfl (fun j _=>by
    unfold H E FranklV10Coupling.entropyTerm
    rw [sum_neg_distrib]))

end FranklV22YZExteriorS4JPre
#print axioms FranklV22YZExteriorS4JPre.actual_conditional_TC_nonnegative
