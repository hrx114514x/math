import Suite.FranklV22YZLateFirstOuterAltCompact
import Suite.FranklV22YZLateFirstOuterAlternateTail
import Suite.FranklV22YZLateFirstOuterAlternateExtended
import Suite.FranklV22YZLateQCoordinateFourTiles

namespace FranklV22YZLateFirstOuterAllActualFromChecks
open Real Set Finset
open scoped BigOperators
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateFirstOuterAlternate
open FranklV22YZLateFirstOuterAlternateTail
open FranklV22YZLateFirstOuterAltCompact
open FranklV22YZLateAtomBox (A0_antitone_closed)

def actualCompactRates : QInterval := ⟨1/512,1⟩

theorem every_actual_alt_affine_site_from_checks {x : ℝ} (X : x∈Set.Ioc (0:ℝ) 1)
    (CA : Holds αI trueIndependent) (CB : Holds βI trueEntropyPrice)
    (CK : Holds kI trueK) (CD : Holds δI trueDelta)
    (N : altCover 13 actualCompactRates=true) :
    0.44*A0 x+0.33≤altSite x := by
  by_cases F : x≤cutoff
  · exact affine_minorant_analytic_zero_tail CA CB CK CD X.1 F
  · apply altCover_sound 13 CA CB CK CD _ N
    constructor
    · norm_num [cutoff] at F
      have px : (1:ℝ)/512≤x := F.le
      simp only [actualCompactRates,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      exact px
    · simpa only [actualCompactRates,Rat.cast_one] using X.2

theorem original_low_outer_prefix_from_checked_site {I : Type*} [Fintype I]
    (p x : I→ℝ) (q : ℝ)
    (CA : Holds αI trueIndependent) (CB : Holds βI trueEntropyPrice)
    (CK : Holds kI trueK) (CD : Holds δI trueDelta) (CP : Holds baseI trueBase)
    (N : altCover 13 actualCompactRates=true)
    (Q1 : (1.05:ℝ)≤A0 0.62675) (q0 : 0.622≤q) (q1 : q≤0.641)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (E : ∑ i,p i*A0 (x i)=A0 q) (recip : (compareM:ℝ)*(∑ i,p i*(x i)⁻¹)≤1) :
    (0.001:ℝ)<
      trueIndependent*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
      sourceΓ*(trueK-(compareTau:ℝ)^2+
        ∑ i,p i*twoBranch (x i/(compareM:ℝ)) (A0 (x i*x i)-trueK) (compareTau:ℝ) 0.09 trueDelta (compareM:ℝ))-
      trueEntropyPrice*A0 q-physicalOffset 0.001 (compareM:ℝ)/(compareM:ℝ)^2 := by
  have Qp := FranklV22YZLateQCoordinateFourTiles.four_actual_q_tiles_entropy_coordinate q0 q1 Q1
  exact actual_low_outer_law_affine_margin_vary_q p x q CA CP P S X E Qp recip
    (fun i=>every_actual_alt_affine_site_from_checks (X i) CA CB CK CD N)

end FranklV22YZLateFirstOuterAllActualFromChecks
#print axioms FranklV22YZLateFirstOuterAllActualFromChecks.original_low_outer_prefix_from_checked_site
