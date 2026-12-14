import Suite.FranklV22YZLateS30Outer001PairTail

namespace FranklV22YZLateS30Outer001OrderedPairTail
open Set FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateS30Outer001TileParameters (admissible admissible_sound)
open FranklV22YZLateS30Outer001DirectedAffine (cutoff cutoffQ tailCheck tailCheck_sound)
open FranklV22YZLateS30AffineAtActualTile (pricedSite)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateFastRawAtom (atomSiteLower_sound)
open FranklV22YZLateFastRawPaidPair (atomRow)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ sourceS)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact bend)

private theorem gamma_sound : Holds gammaI sourceΓ := by
  have G : sourceΓ=((0.2224:ℚ):ℝ) := by norm_num [sourceΓ,sourceS,Rat.cast_ofScientific]
  rw [G]
  exact point_ok _
private theorem gamma0 : 0≤sourceΓ := by norm_num [sourceΓ,sourceS]

open FranklV22YZLateS30Outer001PairTail (tail_pair_from_affine_clip)
open FranklV22YZLateAtomBox (A0_antitone_closed)

def tailPairCell (r : Row) (B : RowI) (Q Y : QInterval) (s b target : ℚ) : Bool :=
  match fastA0Box Q,fastA0Box Y,atomRow r B Y with
  | some Aq,some Ay,some g =>
    let f := min g (add (rmul (point s) Ay) (point b)).lo
    decide (target<B.nBase.lo+f+max 0 (rmul (point s) (sub Aq Ay)).lo)
  | _,_,_ => false

theorem tailPairCell_sound {r : Row} {B : RowI} {Q Y : QInterval} {x y q w : ℝ}
    {s b target : ℚ}
    (Br : rowIntervals r=some B) (HC : admissible r=true)
    (HT : tailCheck r B s b=true) (H : tailPairCell r B Q Y s b target=true)
    (S0 : 0 ≤ (s:ℝ)) (Q0 : q∈Ioc (0:ℝ) 1) (QY : q≤y)
    (HQ : Holds Q q) (HY : Holds Y y) (X : x∈Ioo (0:ℝ) 1) (Xd : x≤cutoff)
    (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (target:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have AX := tailCheck_sound Br HC HT X Xd
  have XSite : (s:ℝ)*A0 x+(b:ℝ)≤atomicSite (indepWeight (r.m:ℝ)) sourceΓ
      (r.m:ℝ) trueK (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) x := by
    simpa only [pricedSite,atomicSite,div_eq_mul_inv] using AX
  obtain ⟨M,_,_,_,_,A,_,_,_,_⟩ := admissible_sound HC
  obtain ⟨Ai,Bi,Ki,Di,Base⟩ := rowIntervals_actual_sound r M Br
  unfold tailPairCell at H
  split at H
  · next Aq Ay g Eq Ey Eg =>
    let f := min g (add (rmul (point s) Ay) (point b)).lo
    have Gsite := atomSiteLower_sound Ai gamma_sound (point_ok r.m) Ki (point_ok r.tau)
      Di Bi (point_ok r.eta) HY gamma0 Eg
    have Cl : (f:ℝ)≤(s:ℝ)*A0 y+(b:ℝ) :=
      (Rat.cast_le.mpr (min_le_right _ _)).trans
        (add_ok (rmul_ok (point_ok s) (fastA0Box_sound HY Ey)) (point_ok b)).1
    have Fy : (f:ℝ)≤_ := (Rat.cast_le.mpr (min_le_left _ _)).trans Gsite
    have DF := (rmul_ok (point_ok s) (sub_ok (fastA0Box_sound HQ Eq) (fastA0Box_sound HY Ey))).1
    have EZ : 0 ≤ (s:ℝ)*(A0 q-A0 y) :=
      mul_nonneg S0 (sub_nonneg.mpr (A0_antitone_closed Q0 Y0 QY))
    have DD : ((max 0 (rmul (point s) (sub Aq Ay)).lo:ℚ):ℝ)≤(s:ℝ)*(A0 q-A0 y) := by
      push_cast
      exact max_le EZ DF
    have J := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true H)
    have J' : (target:ℝ)<(B.nBase.lo:ℝ)+(f:ℝ)+
        ((max 0 (rmul (point s) (sub Aq Ay)).lo:ℚ):ℝ) := by simpa only [Rat.cast_add] using J
    exact (J'.trans_le (add_le_add_left DD _)).trans_le
      (tail_pair_from_affine_clip A ⟨X.1,X.2.le⟩ Y0 W Fit XSite Fy Cl Base.1)
  · contradiction

def tailPairCover (r : Row) (B : RowI) (Q : QInterval) (s b target : ℚ) :
    ℕ→QInterval→Bool
  | 0,Y=>tailPairCell r B Q Y s b target
  | n+1,Y=>if tailPairCell r B Q Y s b target then true else
      tailPairCover r B Q s b target n (left Y) && tailPairCover r B Q s b target n (right Y)

theorem tailPairCover_sound (n : ℕ) {r : Row} {B : RowI} {Q Y : QInterval} {x y q w : ℝ}
    {s b target : ℚ} (Br : rowIntervals r=some B) (HC : admissible r=true)
    (HT : tailCheck r B s b=true) (H : tailPairCover r B Q s b target n Y=true)
    (S0 : 0 ≤ (s:ℝ)) (Q0 : q∈Ioc (0:ℝ) 1) (QY : q≤y)
    (HQ : Holds Q q) (HY : Holds Y y) (X : x∈Ioo (0:ℝ) 1) (Xd : x≤cutoff)
    (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (target:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  induction n generalizing Y with
  | zero => exact tailPairCell_sound Br HC HT H S0 Q0 QY HQ HY X Xd Y0 W Fit
  | succ n ih =>
    by_cases h : tailPairCell r B Q Y s b target=true
    · exact tailPairCell_sound Br HC HT h S0 Q0 QY HQ HY X Xd Y0 W Fit
    · simp only [tailPairCover,if_neg h,Bool.and_eq_true] at H
      rcases box_cases HY with Hleft|Hright
      · exact ih H.1 Hleft
      · exact ih H.2 Hright

end FranklV22YZLateS30Outer001OrderedPairTail
#print axioms FranklV22YZLateS30Outer001OrderedPairTail.tailPairCover_sound
