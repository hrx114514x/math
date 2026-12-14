import Suite.FranklV22YZExteriorLiteralReceiptPriceBudget

namespace FranklV22YZExteriorActualNextPairInformation
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZLateS30RawPayments (finiteKL countReceiptInfo)
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

theorem actual_common_category_tower (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) (c : C) (k : K) :
    (∑ f,if down f=c then commonMass p fine f*categoryLaw p fine d next f k else 0)=
       commonMass p coarse c*categoryLaw p coarse d next c k := by
  classical
  have Fine := (common_law_exact_factor p fine d p0 p1).2.2.2.2.1
  have Coarse := (common_law_exact_factor p coarse d p0 p1).2.2.2.2.1
  unfold categoryLaw oneReturnEvent
  simp_rw [mul_sum]
  have D (f : F) : (if down f=c then
      ∑ a,commonMass p fine f*(if next a=k then commonLaw p fine d f a else 0) else 0)=
      ∑ a,if down f=c then
        commonMass p fine f*(if next a=k then commonLaw p fine d f a else 0) else 0 := by
    by_cases H : down f=c <;> simp [H]
  simp_rw [D]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (fine a)]
  · by_cases H : next a=k <;> by_cases J : down (fine a)=c <;>
      simp [H,J,Fine,Coarse,commonJoint,R]
  · intro f _ H
    by_cases J : down f=c <;> by_cases E : next a=k <;>
      simp [J,E,Fine,commonJoint,Ne.symm H]
  · simp

noncomputable def categoryEntropy (q : K→ℝ) : ℝ :=
  -(∑ k,q k*log (q k))

theorem actual_cross_category_coarsening (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) :
    (∑ f,commonMass p fine f*
       (∑ k,categoryLaw p fine d next f k*log (categoryLaw p coarse d next (down f) k))) =
    ∑ c,commonMass p coarse c*(∑ k,categoryLaw p coarse d next c k*log (categoryLaw p coarse d next c k)) := by
  classical
  let P := categoryLaw p fine d next
  let Q := categoryLaw p coarse d next
  let mf := commonMass p fine
  let mc := commonMass p coarse
  change (∑ f,mf f*(∑ k,P f k*log (Q (down f) k))) =
    ∑ c,mc c*(∑ k,Q c k*log (Q c k))
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have T (c : C) : (∑ f,if down f=c then mf f*P f k else 0)=mc c*Q c k :=
    actual_common_category_tower p p0 p1 coarse fine down R d next c k
  simp_rw [←mul_assoc,←T,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (down f)]
  · simp
  · intro c _ H
    simp [Ne.symm H]
  · simp

/-- Literal conditional mutual information of receipt refinement on the
next-pair category, not an independently supplied function of the cut. -/
theorem actual_finite_receipt_information_eq_entropy_drop
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) :
    countReceiptInfo (commonMass p fine) (categoryLaw p fine d next)
        (fun f=>categoryLaw p coarse d next (down f)) =
    (∑ c,commonMass p coarse c*categoryEntropy (categoryLaw p coarse d next c)) -
    (∑ f,commonMass p fine f*categoryEntropy (categoryLaw p fine d next f)) := by
  classical
  unfold countReceiptInfo finiteKL categoryEntropy
  simp_rw [mul_sub,sum_sub_distrib,mul_neg,sum_neg_distrib]
  simp_rw [mul_sub,sum_sub_distrib]
  have H := actual_cross_category_coarsening p p0 p1 coarse fine down R d next
  rw [H]
  ring

end FranklV22YZExteriorActualNextPairInformation
#print axioms FranklV22YZExteriorActualNextPairInformation.actual_finite_receipt_information_eq_entropy_drop
