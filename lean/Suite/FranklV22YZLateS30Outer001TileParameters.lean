import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZLateOuterPriceBoxes
import Suite.FranklV22YZLateAtomBox

namespace FranklV22YZLateS30Outer001TileParameters
open Real Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateOuterPriceBoxes (sqrtLower)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta)
open FranklV22YZLateFirstOuterConfig (kCode trueK trueDelta)

structure Design where
  lo : ℚ
  hi : ℚ
  tiles : ℕ
  factor : ℚ
  fee : ℚ
  forced : ℚ

def row1 : Design := ⟨0.622,0.850,48,1.04,0.002,0.622⟩
def row2 : Design := ⟨0.850,0.856,16,1.04,0.002,0.625⟩
def row3 : Design := ⟨0.850,0.902,34,1.04,0.002,0.64⟩
def row4 : Design := ⟨0.902,0.91324,24,1.00,0.015,0.64⟩

def tileAt (D : Design) (i : ℕ) : QInterval :=
  ⟨D.lo+(D.hi-D.lo)*i/D.tiles,D.lo+(D.hi-D.lo)*(i+1)/D.tiles⟩

/-- A rational rebuild of the same choice scheme as the original B.5 replay.
No bit-identity with the outside directed arithmetic is asserted. -/
def build (Q : QInterval) (forced factor fee : ℚ) : Option Row := do
  let A ← fastA0Box (point Q.lo)
  let K ← evalRowPoint 0 kCode
  let center := (Q.lo+Q.hi)/2
  let Z ← fastA0Box (point (center^2))
  if 0<A.hi then
    return ⟨max forced (max 0.6112 (0.295/A.hi)),
      factor*sqrtLower (Z.lo-K.hi),fee,0.001⟩
  else none

theorem build_mean_le {Q : QInterval} {forced factor fee : ℚ} {r : Row} {q m : ℝ}
    (H : build Q forced factor fee=some r)
    (L : (Q.lo:ℝ)∈Ioc (0:ℝ) 1) (Q0 : q∈Ioc (0:ℝ) 1) (HQ : Holds Q q)
    (M0 : 0.6112≤m) (MF : (forced:ℝ)≤m) (E : (0.295:ℝ)≤m*A0 q) :
    (r.m:ℝ)≤m := by
  unfold build at H
  cases A : fastA0Box (point Q.lo) <;> simp [A,Option.bind] at H
  rename_i U
  cases K : evalRowPoint 0 kCode <;> simp [K,Option.bind] at H
  rename_i VK
  cases Z : fastA0Box (point (((Q.lo+Q.hi)/2)^2)) <;> simp [Z,Option.bind] at H
  rename_i VZ
  obtain ⟨hU, rfl⟩ := H
  have AC := fastA0Box_sound (point_ok Q.lo) A
  have AQ := A0_antitone_closed L Q0 HQ.1
  have AS := AQ.trans AC.2
  have mp : 0≤m := by linarith only [M0]
  have F : (0.295:ℝ)/(U.hi:ℝ)≤m := by
    apply (div_le_iff₀ (Rat.cast_pos.mpr hU)).2
    exact E.trans (mul_le_mul_of_nonneg_left AS mp)
  change ((max forced (max 0.6112 (0.295/U.hi)):ℚ):ℝ)≤m
  push_cast
  exact max_le MF (max_le M0 F)

theorem build_fixes_allowance_and_floor {Q : QInterval} {forced factor fee : ℚ} {r : Row}
    (H : build Q forced factor fee=some r) :
    r.allowance=0.001 ∧ (0.6112:ℝ)≤(r.m:ℝ) ∧ r.eta=fee := by
  unfold build at H
  cases A : fastA0Box (point Q.lo) <;> simp [A,Option.bind] at H
  rename_i U
  cases K : evalRowPoint 0 kCode <;> simp [K,Option.bind] at H
  rename_i VK
  cases Z : fastA0Box (point (((Q.lo+Q.hi)/2)^2)) <;> simp [Z,Option.bind] at H
  rename_i VZ
  obtain ⟨_, rfl⟩ := H
  refine ⟨rfl,?_,rfl⟩
  have F : (0.6112:ℚ)≤max forced (max 0.6112 (0.295/U.hi)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  simpa only [Rat.cast_ofScientific] using
    (Rat.cast_le.mpr F : ((0.6112:ℚ):ℝ)≤((max forced (max 0.6112 (0.295/U.hi)):ℚ):ℝ))

def admissible (r : Row) : Bool :=
  match rowIntervals r with
  | some B => decide (0<r.m ∧ r.m<1 ∧ 0<r.tau ∧ 0≤r.eta ∧
      0≤B.nD.lo ∧ B.nD.hi*0.09 < r.m^2*r.tau^2 ∧
      0≤B.nA.lo ∧ B.nA.hi≤B.nB.lo ∧ B.nB.hi≤2*B.nA.lo ∧
      0≤B.nK.lo ∧ B.nK.hi≤0.6)
  | none => false

theorem admissible_sound {r : Row} (H : admissible r=true) :
    (r.m:ℝ)∈Ioo (0:ℝ) 1 ∧ 0<(r.tau:ℝ) ∧ 0≤(r.eta:ℝ) ∧
    0≤trueDelta ∧ 0<(r.m:ℝ)^2*(r.tau:ℝ)^2-trueDelta*0.09 ∧
    0 ≤ indepWeight (r.m:ℝ) ∧ indepWeight (r.m:ℝ)≤beta/(r.m:ℝ) ∧
    beta/(r.m:ℝ)≤2*indepWeight (r.m:ℝ) ∧ 0≤trueK ∧ trueK≤0.6 := by
  unfold admissible at H
  split at H
  · next B BR =>
    obtain ⟨m0,m1,t0,e0,d0,d1,a0,ab,ba,k0,k1⟩ := of_decide_eq_true H
    have M : (r.m:ℝ)∈Ioo (0:ℝ) 1 := ⟨Rat.cast_pos.mpr m0,by exact_mod_cast m1⟩
    obtain ⟨A,Bb,K,D,_⟩ := rowIntervals_actual_sound r M BR
    refine ⟨M,Rat.cast_pos.mpr t0,Rat.cast_nonneg.mpr e0,(Rat.cast_nonneg.mpr d0).trans D.1,
      ?_,(Rat.cast_nonneg.mpr a0).trans A.1,(A.2.trans (Rat.cast_le.mpr ab)).trans Bb.1,
      ?_,(Rat.cast_nonneg.mpr k0).trans K.1,?_⟩
    · have T : (B.nD.hi:ℝ)*0.09<(r.m:ℝ)^2*(r.tau:ℝ)^2 := by
        simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific] using (Rat.cast_lt.mpr d1 : ((B.nD.hi*0.09:ℚ):ℝ)<((r.m^2*r.tau^2:ℚ):ℝ))
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_right D.2 (by norm_num)).trans_lt T)
    · have T : (B.nB.hi:ℝ)≤2*(B.nA.lo:ℝ) := by exact_mod_cast ba
      linarith only [Bb.2,T,A.1]
    · have T : (B.nK.hi:ℝ)≤0.6 := by
        simpa only [Rat.cast_ofScientific] using (Rat.cast_le.mpr k1 : (B.nK.hi:ℝ)≤((0.6:ℚ):ℝ))
      exact K.2.trans T
  · contradiction

end FranklV22YZLateS30Outer001TileParameters
#print axioms FranklV22YZLateS30Outer001TileParameters.build_mean_le
#print axioms FranklV22YZLateS30Outer001TileParameters.admissible_sound
