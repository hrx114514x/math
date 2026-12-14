import Suite.FranklV22YZExteriorS5ActualOrientationDistance
import Suite.FranklV22YZExteriorS5ActualOrientationVariance

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedReceiptTower
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

/-- Source S5: fixed genuine orientation pair after both Cauchy steps,
written without dividing by the possibly zero physical variance budget. -/
theorem actual_original_orientation_pair_dispersion {k : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z) (σ τ : Fin k→Fin 2) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let q := commonLaw w receipt d
    let s := fun r=>splitMean (q r) hist d om
    let g := fun r=>gramMean (q r) hist d om
    let m := differingCount σ τ
    let mass := fun h : Fin k→J=>∑ r,gateHistoryWeight w receipt hist d (fun _=>true) r h
    let on := fun h : Fin k→J=>∑ r,gateHistoryWeight w receipt hist d gate r h
    let u := fun h=>1-on h/mass h
    let X := fun h=>orientationMass w receipt hist d gate om h σ
    let Y := fun h=>orientationMass w receipt hist d gate om h τ
    (∑ r,(if gate r then commonMass w receipt r else 0)*(s r/2)^(k-m)*(g r)^m)^2 ≤
        (∑ h,mass h*entropyWeight (u h)) *
        (∑ h,X h*Y h/(mass h*entropyWeight (u h))) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w receipt d
  let W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  let W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have F := actual_original_orientation_distance_bound p p0 p1 receipt hist d gate om Symm σ τ
  dsimp only at F
  have R0 := common_law_exact_factor w receipt d W0 W1
  have G (r : R) := actual_orientation_gram_le_split (q r) (R0.2.2.1 r) (R0.2.2.2.1 r) hist d om
  have Z (r : R) : 0≤(if gate r then commonMass w receipt r else 0) := by
    split
    · exact R0.1 r
    · exact le_rfl
  have H : 0≤∑ r,(if gate r then commonMass w receipt r else 0)*
        (splitMean (q r) hist d om/2)^(k-differingCount σ τ)*(gramMean (q r) hist d om)^differingCount σ τ := by
    exact sum_nonneg fun r _=>mul_nonneg
      (mul_nonneg (Z r) (pow_nonneg (div_nonneg (by linarith only [(G r).1,(G r).2.1]) (by norm_num)) _))
      (pow_nonneg (G r).1 _)
  exact (pow_le_pow_left₀ H F 2).trans
    (actual_original_orientation_second_cauchy w W0 W1 receipt hist d gate om σ τ)

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_orientation_pair_dispersion
