import Suite.FranklV22YZExteriorS5OriginalRatePhysicalMixture
import Suite.FranklV22YZExteriorActualS5ReceiptMI

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorActualMarkedFactorCharge (nextPair)
open FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualCross (forecast)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open FranklV22YZLateS30RawPayments (finiteKL)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- At one actual original present coarse cell, the geometric-mean lower
bound uses the same precise raw finer receipt, sole-omission categories,
physical predictor rates and per-cell KL as the charged ν term. -/
theorem actual_rate_lower_at_original_present_cell {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (a b : P) (K : ℝ) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let om := fun z=> !(X z i)
    let C := ownUnionReceipt pre om
    let F := physicalFine H X pre
    let c := (a,b,true)
    let x := FranklV22YZLateS30LiteralPrefix.forecast p pre om a
    let y := FranklV22YZLateS30LiteralPrefix.forecast p pre om b
    let α := x*(1-y)/(1-x*y)
    let β := y*(1-x)/(1-x*y)
    let Q := categoryLaw w C d (nextPair om) c
    let μ := sourceRateMixtureWeight w F C (physicalDown i) c
    let U := sourceRateMixtureLaw w F C (physicalDown i) d (nextPair om) c
    0<commonMass w C c → x∈Ioo (0:ℝ) 1 → y∈Ioo (0:ℝ) 1 →
    √β/√α≤K → √α/√β≤K →
    √α*√β-K*(∑ f,μ f*finiteKL (U f) Q) ≤
      ∑ f,μ f*(√(U f (true,false))*√(U f (false,true))) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun z=> !(X z i)
  let C := ownUnionReceipt pre om
  let F := physicalFine H X pre
  let c := (a,b,true)
  let x := FranklV22YZLateS30LiteralPrefix.forecast p pre om a
  let y := FranklV22YZLateS30LiteralPrefix.forecast p pre om b
  let α := x*(1-y)/(1-x*y)
  let β := y*(1-x)/(1-x*y)
  let Q := categoryLaw w C d (nextPair om) c
  let μ := sourceRateMixtureWeight w F C (physicalDown i) c
  let U := sourceRateMixtureLaw w F C (physicalDown i) d (nextPair om) c
  intro C0 HX HY K0 K1
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have Mix := original_rate_mixture_has_exact_categories w W0 W1 F C
    (physicalDown i) (physicalDown_exact H X pre i) d (nextPair om) c C0
  have G := common_law_exact_factor w C d W0 W1
  have Q0 (j : Bool×Bool) : 0≤Q j := event_nonneg _ (G.2.2.1 c) _
  have Q1 : ∑ j,Q j=1 := categoryLaw_normalized w W0 W1 C d (nextPair om) c
  obtain ⟨L,_,R⟩ := actual_original_own_union_reference p p0 pre om d a b C0
  have Qa : Q (true,false)=α := by
    change oneReturnEvent (commonLaw w C d c) (fun z=>nextPair om z=(true,false))=α
    simpa [nextPair,Prod.mk.injEq,α,x,y] using L
  have Qb : Q (false,true)=β := by
    change oneReturnEvent (commonLaw w C d c) (fun z=>nextPair om z=(false,true))=β
    simpa [nextPair,Prod.mk.injEq,β,x,y] using R
  have U0 : x*y<1 := (mul_lt_mul_of_pos_right HX.2 HY.1).trans_le (by simpa using HY.2.le)
  have A0 : 0<α := div_pos (mul_pos HX.1 (sub_pos.mpr HY.2)) (sub_pos.mpr U0)
  have B0 : 0<β := div_pos (mul_pos HY.1 (sub_pos.mpr HX.2)) (sub_pos.mpr U0)
  have D := actual_original_average_geom_lower μ U Q (true,false) (false,true)
    (by decide) K Mix.1 Mix.2.1 Mix.2.2.1 Mix.2.2.2.1 Q0 Q1
    (by rwa [Qa]) (by rwa [Qb]) (by rwa [Qa,Qb]) (by rwa [Qa,Qb])
    Mix.2.2.2.2.1 Mix.2.2.2.2.2
  rw [Qa,Qb] at D
  exact D

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_rate_lower_at_original_present_cell
