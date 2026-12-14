import Suite.FranklV22YZExteriorActualSourceInformation
import Suite.FranklV22YZReceiptFuture

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualNextPairInformation FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZEndpointGibbs (H E push)
open FranklV22YZReceiptFuture (hObs pair)
open scoped BigOperators
open Classical
variable {S I K A P : Type*} [Fintype S] [Fintype I] [Fintype K] [Fintype A] [Fintype P]

theorem commonMass_pair_category (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : S→I) (next : S→K) (d : S) (c : I) (k : K) :
    commonMass p obs c*categoryLaw p obs d next c k=commonMass p (pair obs next) (c,k) := by
  classical
  have J := (common_law_exact_factor p obs d p0 p1).2.2.2.2.1 c
  unfold categoryLaw oneReturnEvent commonMass
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change commonMass p obs c*(if next a=k then commonLaw p obs d c a else 0) =
    commonJoint p (pair obs next) (c,k) a
  by_cases F : next a=k <;> by_cases G : obs a=c <;> simp [F,G,J,commonJoint,pair]

theorem actual_cond_eq_weighted_category_entropy [DecidableEq I] [DecidableEq K]
    (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : S→I) (next : S→K) (d : S) :
    FranklV22YZReceiptFuture.cond p next obs = ∑ c,commonMass p obs c*categoryEntropy (categoryLaw p obs d next c) := by
  classical
  let m := commonMass p obs
  let l := categoryLaw p obs d next
  have P (c : I) (k : K) : m c*l c k=commonMass p (pair obs next) (c,k) :=
    commonMass_pair_category p p0 p1 obs next d c k
  have P0 (c : I) : 0≤m c := (common_law_exact_factor p obs d p0 p1).1 c
  have L0 (c : I) (k : K) : 0≤l c k :=
    FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _ ((common_law_exact_factor p obs d p0 p1).2.2.1 c) _
  have L1 (c : I) : ∑ k,l c k=1 := categoryLaw_normalized p p0 p1 obs d next c
  have MassPush (f : S→I) (i : I) : push f p i=commonMass p f i := by
    unfold push commonMass commonJoint
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases Z : f z=i <;> simp [Z]
  have MassPushPair (f : S→I×K) (i : I×K) : push f p i=commonMass p f i := by
    unfold push commonMass commonJoint
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases Z : f z=i <;> simp [Z]
  have L (c : I) (k : K) :
      (m c*l c k)*log (m c*l c k) =
        m c*(l c k*log (l c k)) + (m c*log (m c))* l c k := by
    by_cases A : m c=0
    · simp [A]
    by_cases B : l c k=0
    · simp [B]
    rw [log_mul A B]
    ring
  unfold FranklV22YZReceiptFuture.cond hObs H E categoryEntropy
  simp_rw [MassPushPair,MassPush]
  rw [Fintype.sum_prod_type]
  simp_rw [←P,L,sum_add_distrib,←mul_sum,L1,mul_one,mul_neg,sum_neg_distrib]
  ring

/-- Original [S5] ν in the same finite conditional entropy representation
used by the literal future-receipt telescope. -/
theorem physical_nu_equals_source_cond [DecidableEq P] {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (ih : P→Fin M→Bool) (enc : ∀ a,ih (pre a)=H a) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let next := fun z : A×A=>(X z.1 i,X z.2 i)
    let obsCT := fun z : A×A=>(((finiteReceipt H X z).1,pre z.1,pre z.2),(finiteReceipt H X z).2 i)
    let obsRC := fun z : A×A=>(finiteReceipt H X z,((finiteReceipt H X z).1,pre z.1,pre z.2))
    physicalν p pre H X d i=FranklV22YZReceiptFuture.cond w next obsCT-FranklV22YZReceiptFuture.cond w next obsRC := by
  dsimp only
  have W0 (z : A×A) : 0≤p z.1*p z.2 := mul_nonneg (p0 z.1) (p0 z.2)
  have W1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  rw [actual_cond_eq_weighted_category_entropy _ W0 W1 _ _ d,
    actual_cond_eq_weighted_category_entropy _ W0 W1 _ _ d]
  exact physical_original_source_nu p p0 p1 pre H X d i ih enc

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.physical_nu_equals_source_cond
