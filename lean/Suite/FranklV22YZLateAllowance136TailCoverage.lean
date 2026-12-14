import Suite.FranklV22YZLateAllowance136TailNative
import Suite.FranklV22YZLateOuterMeanTransport
import Suite.FranklV22YZLateFirstOuterFourRateNative

namespace FranklV22YZLateAllowance136TailCoverage
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136TailReal (cutoff original_outer_136_tail_affine_bound)
open FranklV22YZLateAllowance136TailNative
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

noncomputable def fullTailExpression (r : Row) (q y : ℝ) := 
  sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ)+
    atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ)
      trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) y+1.4*(A0 q-A0 y)

theorem tailCell_sound {r : Row} {B : RowI} {Y : QInterval} {coord target : ℚ} {q y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (I : rowIntervals r=some B)
    (HY : Holds Y y) (B0 : (coord:ℝ)≤A0 q) (by0 : A0 y≤A0 q)
    (H : tailCell r B coord Y target=true) :
    (target:ℝ)<fullTailExpression r q y := by
  unfold tailCell at H
  split at H
  · next A f eA ef =>
    have W : target<B.nBase.lo+f+1.4*max 0 (coord-A.hi) := of_decide_eq_true H
    have W' : (target:ℝ)<((B.nBase.lo+f+1.4*max 0 (coord-A.hi):ℚ):ℝ) := Rat.cast_lt.mpr W
    push_cast [Rat.cast_ofScientific] at W'
    have Yhi := (A0Box_sound HY eA).2
    have P : max 0 ((coord:ℝ)-(A.hi:ℝ))≤A0 q-A0 y :=
      max_le (sub_nonneg.mpr by0) (sub_le_sub B0 Yhi)
    obtain ⟨a,b,k,d,base⟩ := rowIntervals_actual_sound r M I
    have G : Holds gammaI sourceΓ := by
      have E : sourceΓ=((0.2224:ℚ):ℝ) := by
        norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
      rw [E]
      exact point_ok _
    have G0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
    have S := atomSiteLower_sound a G (point_ok r.m) k (point_ok r.tau) d b (point_ok r.eta) HY G0 ef
    unfold fullTailExpression
    exact W'.trans_le (add_le_add (add_le_add base.1 S)
      (mul_le_mul_of_nonneg_left P (by norm_num)))
  · contradiction

theorem tailCover_sound (n : ℕ) {r : Row} {B : RowI} {Y : QInterval} {coord target : ℚ} {q y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (I : rowIntervals r=some B)
    (HY : Holds Y y) (B0 : (coord:ℝ)≤A0 q) (by0 : A0 y≤A0 q)
    (H : tailCover r B coord target n Y=true) :
    (target:ℝ)<fullTailExpression r q y := by
  induction n generalizing Y with
  | zero=>exact tailCell_sound M I HY B0 by0 H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact tailCell_sound M I HY B0 by0 L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HY with P|P
      · exact ih P T
      · exact ih P U

theorem actual_checked_tail_one_dim (n : ℕ) {r : Row} {Y : QInterval} {qh target : ℚ} {q y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (Q : q∈Ioc (0:ℝ) 1) (YY : y∈Ioc (0:ℝ) 1)
    (Qh : (qh:ℝ)∈Ioc (0:ℝ) 1) (Q0 : q≤(qh:ℝ)) (BY : q≤y) (HY : Holds Y y)
    (H : tailPhysical r qh target n Y=true) :
    (target:ℝ)<fullTailExpression r q y := by
  unfold tailPhysical at H
  split at H
  · next B A eB eA =>
    have B0 := (A0Box_sound (point_ok qh) eA).1.trans (A0_antitone_closed Q Qh Q0)
    exact tailCover_sound n M eB HY B0 (A0_antitone_closed Q YY BY) H
  · contradiction

def coarseRowCheck (r : Row) : Bool :=
  match rowIntervals r with
  | none=>false
  | some P=>decide ((1:ℚ)≤P.nA.lo ∧ P.nA.hi≤1.001 ∧
      1.88≤P.nB.lo ∧ P.nB.hi≤1.9 ∧ 0≤P.nK.lo ∧ P.nK.hi≤0.5 ∧
      0≤P.nD.lo ∧ P.nD.hi≤0.254)

theorem coarseRowCheck_sound {r : Row} (M : (r.m:ℝ)∈Ioo 0 1)
    (H : coarseRowCheck r=true) :
    (1:ℝ) ≤ indepWeight (r.m:ℝ) ∧ indepWeight (r.m:ℝ)≤1.001 ∧
      (1.88:ℝ)≤beta/(r.m:ℝ) ∧ beta/(r.m:ℝ)≤1.9 ∧ (0:ℝ)≤trueK ∧ trueK≤0.5 ∧
      (0:ℝ)≤trueDelta ∧ trueDelta≤0.254 := by
  unfold coarseRowCheck at H
  split at H
  · contradiction
  · next P E =>
    have W : (1:ℚ)≤P.nA.lo ∧ P.nA.hi≤1.001 ∧ 1.88≤P.nB.lo ∧ P.nB.hi≤1.9 ∧
      0≤P.nK.lo ∧ P.nK.hi≤0.5 ∧ 0≤P.nD.lo ∧ P.nD.hi≤0.254 := of_decide_eq_true H
    obtain ⟨a0,a1,b0,b1,k0,k1,d0,d1⟩ := W
    obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M E
    have ar0 : ((1:ℚ):ℝ)≤(P.nA.lo:ℝ) := Rat.cast_le.mpr a0
    have ar1 : (P.nA.hi:ℝ)≤((1.001:ℚ):ℝ) := Rat.cast_le.mpr a1
    have br0 : ((1.88:ℚ):ℝ)≤(P.nB.lo:ℝ) := Rat.cast_le.mpr b0
    have br1 : (P.nB.hi:ℝ)≤((1.9:ℚ):ℝ) := Rat.cast_le.mpr b1
    have kr0 : ((0:ℚ):ℝ)≤(P.nK.lo:ℝ) := Rat.cast_le.mpr k0
    have kr1 : (P.nK.hi:ℝ)≤((0.5:ℚ):ℝ) := Rat.cast_le.mpr k1
    have dr0 : ((0:ℚ):ℝ)≤(P.nD.lo:ℝ) := Rat.cast_le.mpr d0
    have dr1 : (P.nD.hi:ℝ)≤((0.254:ℚ):ℝ) := Rat.cast_le.mpr d1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [Rat.cast_one] using ar0.trans a.1
    · simpa only [Rat.cast_ofScientific] using a.2.trans ar1
    · simpa only [Rat.cast_ofScientific] using br0.trans b.1
    · simpa only [Rat.cast_ofScientific] using b.2.trans br1
    · simpa only [Rat.cast_zero] using kr0.trans k.1
    · simpa only [Rat.cast_ofScientific] using k.2.trans kr1
    · simpa only [Rat.cast_zero] using dr0.trans d.1
    · simpa only [Rat.cast_ofScientific] using d.2.trans dr1

theorem actual_tail_upper_coords_sound (H : firstTwoCoords=true) :
    A0 (0.622:ℝ)≤1.1 ∧ A0 ((0.622:ℝ)^2)≤1.8 := by
  unfold firstTwoCoords at H
  split at H
  · next A B EA EB =>
    have W : A.hi≤(1.1:ℚ) ∧ B.hi≤(1.8:ℚ) := of_decide_eq_true H
    have P := (A0Box_sound (point_ok (0.622:ℚ)) EA).2
    have Q := (A0Box_sound (point_ok ((0.622:ℚ)^2)) EB).2
    have ar : (A.hi:ℝ)≤((1.1:ℚ):ℝ) := Rat.cast_le.mpr W.1
    have br : (B.hi:ℝ)≤((1.8:ℚ):ℝ) := Rat.cast_le.mpr W.2
    constructor
    · simpa only [Rat.cast_ofScientific] using P.trans ar
    · simpa only [Rat.cast_ofScientific,Rat.cast_pow] using Q.trans br
  · contradiction

theorem actual_checked_whole_positive_small_rate_tail {r : Row} {Y : QInterval} {qh : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (Q : q∈Ioc (0:ℝ) 1) (YY : y∈Ioc (0:ℝ) 1)
    (Qh : (qh:ℝ)∈Ioc (0:ℝ) 1) (Q0 : q≤(qh:ℝ)) (BY : q≤y) (HY : Holds Y y)
    (X : x∈Ioo (0:ℝ) 1) (xd : x≤cutoff) (Ylo : 0.85≤y)
    (W : w∈Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=A0 q)
    (Mlo : 0.622≤(r.m:ℝ)) (Mhi : (r.m:ℝ)≤0.625) (Tlo : 0.548≤(r.tau:ℝ)) (Thi : (r.tau:ℝ)≤0.592)
    (Hlo : 0.002≤(r.eta:ℝ)) (Hhi : (r.eta:ℝ)≤0.006)
    (HC : coarseRowCheck r=true) (H0 : firstTwoCoords=true) (HR : tailPhysical r qh 0.001 11 Y=true) :
    (0.001:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  obtain ⟨a0,a1,b0,b1,k0,k1,d0,d1⟩ := coarseRowCheck_sound M HC
  obtain ⟨s0,s1⟩ := actual_tail_upper_coords_sound H0
  have E := actual_checked_tail_one_dim 11 M Q YY Qh Q0 BY HY HR
  have U := original_outer_136_tail_affine_bound (extra:=offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) a0 a1 b0 b1 k0 k1 d0 d1
    Mlo Mhi Tlo Thi Hlo Hhi X xd YY Q BY Ylo W fit s0 s1
  simpa only [Rat.cast_ofScientific] using E.trans_le U

end FranklV22YZLateAllowance136TailCoverage
#print axioms FranklV22YZLateAllowance136TailCoverage.actual_checked_whole_positive_small_rate_tail
