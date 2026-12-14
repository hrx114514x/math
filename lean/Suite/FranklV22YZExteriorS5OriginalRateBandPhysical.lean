import Suite.FranklV22YZExteriorS5OriginalRateBandLedger
import Suite.FranklV22YZExteriorS5OriginalRateGramFusion

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorS5ActualOrientationMix (siteGeomMean)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- Literal source S5 `β_i−M_iν_i≤B_i`. Both sides use the initial
independent arm law and the same physical common receipt. Nothing is
assumed about the mean of the conditional posteriors. -/
theorem actual_original_rate_band_B_star {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (B : P→P→Prop) (K : ℝ) (K0 : 0≤K) :
    let om := fun z=> !(X z i)
    let x := fun a=>forecast p pre om a
    (∀ a b,B a b→ x a∈Ioo (0:ℝ) 1 ∧ x b∈Ioo (0:ℝ) 1 ∧
      √(x b*(1-x a)/(1-x a*x b))/√(x a*(1-x b)/(1-x a*x b))≤K ∧
      √(x a*(1-x b)/(1-x a*x b))/√(x b*(1-x a)/(1-x a*x b))≤K) →
    (∑ c : P×P×Bool,if c.2.2=true ∧ B c.1 c.2.1 then
       (prefixMass p pre c.1*prefixMass p pre c.2.1)*
         √(x c.1*(1-x c.1)*x c.2.1*(1-x c.2.1)) else 0) -
       K*physicalν p pre H X d i ≤
      siteGeomMean p (finiteReceipt H X) (fun z=>(pre z.1,pre z.2)) d (fun r=>r.2 i) om := by
  dsimp only
  intro HB
  rw [actual_rate_fine_gram_is_original_site_B p p0 p1 pre H X d i]
  exact actual_original_rate_band_paid p p0 p1 pre H X d i B K K0 HB

theorem actual_original_receipt_arm_swap {M N : ℕ}
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (z : A×A) :
    finiteReceipt H X z.swap=finiteReceipt H X z := by
  apply Prod.ext
  · funext j
    change countBit (H z.2 j) (H z.1 j)=countBit (H z.1 j) (H z.2 j)
    cases A : H z.1 j <;> cases B : H z.2 j <;> rfl
  · funext j
    change (X z.2 j || X z.1 j) = (X z.1 j || X z.2 j)
    exact Bool.or_comm _ _

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_original_rate_band_B_star
