import Suite.FranklV22YZExteriorS5OriginalRatePhysicalCell
import Suite.FranklV22YZExteriorS5ActualOrientationSum
import Suite.FranklV22YZExteriorActualJointLawFusion

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorActualMarkedFactorCharge (nextPair)
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualJointLawFusion
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorS5ActualOrientationMix (siteGeomMean)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- The true B in the orientation dispersion is exactly the Gram average
of the fine observations used by the original physical ν charges. -/
theorem actual_rate_fine_gram_is_original_site_B {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let om := fun z=> !(X z i)
    let F := physicalFine H X pre
    let V := fun f=>categoryLaw w F d (nextPair om) f
    siteGeomMean p (finiteReceipt H X) (fun z=>(pre z.1,pre z.2)) d (fun r=>r.2 i) om =
      ∑ f,if f.1.2 i then commonMass w F f*(√(V f (true,false))*√(V f (false,true))) else 0 := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun z=> !(X z i)
  let F := physicalFine H X pre
  let rc := finiteReceipt H X
  let h := fun z : A×A=>(pre z.1,pre z.2)
  let q := commonLaw w rc d
  let V := fun f=>categoryLaw w F d (nextPair om) f
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  change siteGeomMean p rc h d (fun r=>r.2 i) om=_
  unfold siteGeomMean gramMean
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  by_cases G : (r.2 i)=true
  · simp only [G,if_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro h0 _
    have E0 : commonMass w F (r,h0)=commonMass w rc r*commonMass (q r) h h0 :=
      joint_history_mass_factor w W0 W1 rc h d r h0
    change commonMass w rc r * (commonMass (q r) h h0 * √(
      oneReturnEvent (commonLaw (q r) h d h0) (soleLeft om) *
      oneReturnEvent (commonLaw (q r) h d h0) (soleRight om)))=
       commonMass w F (r,h0)*(√(V (r,h0) (true,false))*√(V (r,h0) (false,true)))
    rw [←mul_assoc,←E0]
    have Q := common_law_exact_factor w F d W0 W1
    rcases eq_or_lt_of_le (Q.1 (r,h0)) with Z | Z
    · simp [←Z]
    · have Eq : commonLaw (q r) h d h0=commonLaw w F d (r,h0) :=
        actual_receipt_own_history_fusion w W0 W1 rc h d r h0 Z
      rw [Eq]
      have L : oneReturnEvent (commonLaw w F d (r,h0)) (soleLeft om)=V (r,h0) (true,false) := by
        unfold V categoryLaw
        congr 1
        funext z
        apply propext
        simp [soleLeft,nextPair]
      have R : oneReturnEvent (commonLaw w F d (r,h0)) (soleRight om)=V (r,h0) (false,true) := by
        unfold V categoryLaw
        congr 1
        funext z
        apply propext
        simp [soleRight,nextPair]
      have NN : 0≤V (r,h0) (true,false) :=
        FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _ (Q.2.2.1 (r,h0)) _
      rw [L,R,Real.sqrt_mul NN]
  · simp [G]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_rate_fine_gram_is_original_site_B
