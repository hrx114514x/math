import Suite.FranklV22YZLateFirstOuterAlternate
import Suite.FranklV22YZLateFirstOuterCompact
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateFirstOuterAltCompact
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateAtomBox (A0Box A0Box_sound atomSiteLower atomSiteLower_sound)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateFirstOuterAlternate (altSite altEta)
open FranklV22YZLateFirstOuterCompact (gammaI)

def altCheck (X : QInterval) : Bool :=
  match A0Box X, atomSiteLower αI gammaI (point compareM) kI (point compareTau) δI βI (point altEta) X with
  | some A,some lo => decide ((0.44:ℚ)*A.hi+0.33≤lo)
  | _,_ => false

theorem altCheck_sound {X : QInterval} {x : ℝ}
    (CA : Holds αI trueIndependent) (CB : Holds βI trueEntropyPrice)
    (CK : Holds kI trueK) (CD : Holds δI trueDelta)
    (HX : Holds X x) (H : altCheck X=true) :
    0.44*A0 x+0.33≤altSite x := by
  have G : Holds gammaI sourceΓ := by
    have G : sourceΓ=((0.2224:ℚ):ℝ) := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
    rw [G]
    exact point_ok _
  have γ0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold altCheck at H
  split at H
  · next A l HA HL =>
    have P := A0Box_sound HX HA
    have V := atomSiteLower_sound CA G (point_ok compareM) CK (point_ok compareTau)
      CD CB (point_ok altEta) HX γ0 HL
    have Wq : (0.44:ℚ)*A.hi+0.33≤l := of_decide_eq_true H
    have Wr : (((0.44:ℚ)*A.hi+0.33 : ℚ):ℝ)≤(l:ℝ) := Rat.cast_le.mpr Wq
    have W : (0.44:ℝ)*(A.hi:ℝ)+0.33≤(l:ℝ) := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofScientific] using Wr
    exact (add_le_add_right (mul_le_mul_of_nonneg_left P.2 (by norm_num)) _).trans (W.trans V)
  · contradiction

def altCover : ℕ→QInterval→Bool
  | 0,X => altCheck X
  | n+1,X => altCheck X || (altCover n (left X) && altCover n (right X))

theorem altCover_sound (n : ℕ) {X : QInterval} {x : ℝ}
    (CA : Holds αI trueIndependent) (CB : Holds βI trueEntropyPrice)
    (CK : Holds kI trueK) (CD : Holds δI trueDelta)
    (HX : Holds X x) (H : altCover n X=true) :
    0.44*A0 x+0.33≤altSite x := by
  induction n generalizing X with
  | zero=>exact altCheck_sound CA CB CK CD HX H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact altCheck_sound CA CB CK CD HX L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with P|P
      · exact ih P T
      · exact ih P U

end FranklV22YZLateFirstOuterAltCompact
#print axioms FranklV22YZLateFirstOuterAltCompact.altCover_sound
