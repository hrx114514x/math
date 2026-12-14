import Suite.FranklV22YZExteriorS5OriginalRatePhysicalWeighted
import Suite.FranklV22YZExteriorS5OriginalRatePresentMass

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualMarkedFactorCharge (nextPair)
open FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZLateS30RawPayments (finiteKL)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- Source β contribution at one genuine original predecessor pair after
returning to original (unconditional) fine receipt weights. This is the
raw, not normalized, per-cell loss bound; no KL is added to the ledger. -/
theorem actual_rate_lower_original_weighted_cell {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (a b : P) (K : ℝ) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let om := fun z=> !(X z i)
    let C := ownUnionReceipt pre om
    let F := physicalFine H X pre
    let c := (a,b,true)
    let x := forecast p pre om a
    let y := forecast p pre om b
    let α := x*(1-y)/(1-x*y)
    let β := y*(1-x)/(1-x*y)
    let Q := categoryLaw w C d (nextPair om) c
    let V := fun f=>categoryLaw w F d (nextPair om) f
    0<commonMass w C c → x∈Ioo (0:ℝ) 1 → y∈Ioo (0:ℝ) 1 →
    √β/√α≤K → √α/√β≤K →
    (prefixMass p pre a*prefixMass p pre b)*√(x*(1-x)*y*(1-y)) -
       K*sourceRateFibreSum (physicalDown i) c (fun f=>commonMass w F f*finiteKL (V f) Q) ≤
      sourceRateFibreSum (physicalDown i) c (fun f=>commonMass w F f*(√(V f (true,false))*√(V f (false,true)))) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun z=> !(X z i)
  let C := ownUnionReceipt pre om
  let F := physicalFine H X pre
  let c := (a,b,true)
  let x := forecast p pre om a
  let y := forecast p pre om b
  let α := x*(1-y)/(1-x*y)
  let β := y*(1-x)/(1-x*y)
  let Q := categoryLaw w C d (nextPair om) c
  let V := fun f=>categoryLaw w F d (nextPair om) f
  let μ := sourceRateMixtureWeight w F C (physicalDown i) c
  let U := sourceRateMixtureLaw w F C (physicalDown i) d (nextPair om) c
  let m := commonMass w C c
  intro C0 HX HY K0 K1
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have L := actual_rate_lower_at_original_present_cell p p0 p1 pre H X d i a b K C0 HX HY K0 K1
  try dsimp only at L
  change √α*√β-K*(∑ f,μ f*finiteKL (U f) Q) ≤
    ∑ f,μ f*(√(U f (true,false))*√(U f (false,true))) at L
  have L' := mul_le_mul_of_nonneg_left L C0.le
  change m*(√α*√β-K*(∑ f,μ f*finiteKL (U f) Q))≤
      m*(∑ f,μ f*(√(U f (true,false))*√(U f (false,true)))) at L'
  have E0 := physical_rate_score_recover_fine_weights w W0 W1 F C
    (physicalDown i) d (nextPair om) c C0 (fun v=>finiteKL v Q)
  have E1 := physical_rate_score_recover_fine_weights w W0 W1 F C
    (physicalDown i) d (nextPair om) c C0 (fun v=>√(v (true,false))*√(v (false,true)))
  try dsimp only at E0 E1
  change m*(∑ f,μ f*finiteKL (U f) Q)=_ at E0
  change m*(∑ f,μ f*(√(U f (true,false))*√(U f (false,true))))=_ at E1
  have MM := actual_rate_original_present_history_mass p p0 pre om a b
  change m=(prefixMass p pre a*prefixMass p pre b)*(1-x*y) at MM
  have Z : m*(√α*√β)=(prefixMass p pre a*prefixMass p pre b)*√(x*(1-x)*y*(1-y)) := by
    rw [MM]
    change (prefixMass p pre a*prefixMass p pre b)*(1-x*y)*(√α*√β)=_
    rw [mul_assoc,←mul_assoc (1-x*y),original_union_weight_geom_identity HX HY]
  rw [mul_sub,Z,mul_left_comm m K,E0,E1] at L'
  exact L'

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_rate_lower_original_weighted_cell
