import Suite.FranklV22YZLateFirstOuterConfig
import Suite.FranklV22YZLatePaidPairBox

namespace FranklV22YZLateFirstOuterCompact
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateWeightBox
open FranklV22YZLatePaidPairBox
open FranklV22YZLateAtomBox

def gammaI : QInterval := point 0.2224
def firstQL : QInterval := ⟨0.622,0.62675⟩
def hardXL : QInterval := ⟨0.465,0.470⟩
def hardYL : QInterval := ⟨0.998,1⟩

def siteFirst (X : QInterval) : Option ℚ :=
  atomSiteLower αI gammaI (point compareM) kI (point compareTau) δI βI (point reciprocal) X
def pairFirst (Q X Y : QInterval) : Option ℚ := do
  let f ← siteFirst X
  let g ← siteFirst Y
  return pairEvalLower αI X Y (weightBox Q X Y) baseI.lo f g

theorem pairFirst_actual_sound {Q X Y : QInterval} {q x y w : ℝ} {l : ℚ}
    (a : contained αCode αI=true) (b : contained βCode βI=true)
    (k : contained kCode kI=true) (d : contained δCode δI=true)
    (p : contained baseCode baseI=true)
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Set.Ioc (0:ℝ) 1) (Y0 : y∈Set.Ioc (0:ℝ) 1) (xy : x≤y)
    (W0 : w∈Set.Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=A0 q) (H : pairFirst Q X Y=some l) :
    (l:ℝ)≤twoAtoms trueIndependent sourceΓ (compareM:ℝ) trueK (compareTau:ℝ) trueDelta
      trueEntropyPrice (reciprocal:ℝ) (physicalOffset 0.001 (compareM:ℝ)/(compareM:ℝ)^2) x y w := by
  obtain ⟨hα,hβ,hk,hδ,hp⟩ := actual_first_config_from_closed_directed_results a b k d p
  have G : Holds gammaI sourceΓ := by
    have G : sourceΓ=((0.2224:ℚ):ℝ) := by
      norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
    rw [G]
    exact point_ok _
  have γ0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  have α0 : 0≤trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] :
    0≤(αI.lo:ℝ)).trans hα.1
  unfold pairFirst at H
  cases F : siteFirst X with
  | none => simp [F] at H
  | some f =>
    cases E : siteFirst Y with
    | none => simp [F,E] at H
    | some g =>
      have Eq : pairEvalLower αI X Y (weightBox Q X Y) baseI.lo f g=l := by
        simpa [F,E] using H
      rw [←Eq]
      have FP := atomSiteLower_sound hα G (point_ok compareM) hk (point_ok compareTau)
        hδ hβ (point_ok reciprocal) HX γ0 F
      have GP := atomSiteLower_sound hα G (point_ok compareM) hk (point_ok compareTau)
        hδ hβ (point_ok reciprocal) HY γ0 E
      have WP := weightBox_sound HQ HX HY W0 fit
      have B := weightBox_closed Q X Y
      exact pairEvalLower_sound hα α0 HX HY WP X0 Y0 xy B.1 B.2 FP GP hp.1

end FranklV22YZLateFirstOuterCompact
#print axioms FranklV22YZLateFirstOuterCompact.pairFirst_actual_sound
