import Suite.FranklV22YZLateS30Outer001TileParameters
import Suite.FranklV22YZLateS30AffineAtActualTile
import Suite.FranklV22YZLateFastRawPaidPair
import Suite.FranklV22YZLateOuterTailRoot
import Suite.FranklV22YZLateOuterSmallTail
import Suite.FranklV22YZLatePairTailSeries

namespace FranklV22YZLateS30Outer001DirectedAffine
open Real Set Finset FranklV22YZIntervals FranklV22YZEarlyActualJet
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30AffineAtActualTile (pricedSite strict_true_normalized_tile_of_affine_margin)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateFastRawAtom (atomSiteLower atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterTailRoot (original_D2_tail_constrained)
open FranklV22YZLateOuterSmallTail (cap entropy_cap entropy_cap_mono)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)
open FranklV22YZLateTwoRootRaw (Bk)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope)

def cutoffQ : ℚ := 1/512
noncomputable def cutoff : ℝ := (cutoffQ:ℝ)

private theorem cutoff0 : 0<cutoff := by norm_num [cutoff,cutoffQ]
private theorem cutoff1 : cutoff<1 := by norm_num [cutoff,cutoffQ]
private theorem cutoff_log : log cutoff= -9*log 2 := by
  rw [show cutoff=((2:ℝ)^9)⁻¹ by norm_num [cutoff,cutoffQ],log_inv,log_pow]
  norm_num
private theorem cutoff_cap : cap cutoff≤0.0142 := by
  unfold cap
  rw [cutoff_log]
  norm_num [cutoff,cutoffQ]
  linarith only [log_two_lt_d9]
private theorem cutoff_slope : (0.6:ℝ)≤entropySlope (cutoff*cutoff) := by
  have P : 0<cutoff*cutoff := mul_pos cutoff0 cutoff0
  have J : 0<1-cutoff*cutoff := by norm_num [cutoff,cutoffQ]
  have E : entropySlope (cutoff*cutoff)=log ((1-cutoff*cutoff)/(cutoff*cutoff)) := by
    rw [log_div J.ne' P.ne']; rfl
  rw [E]
  have A : (2:ℝ)≤(1-cutoff*cutoff)/(cutoff*cutoff) := by norm_num [cutoff,cutoffQ]
  exact (by linarith [log_two_gt_d9] : (0.6:ℝ)≤log 2).trans (log_le_log (by norm_num) A)
private theorem cutoff_Bk {k : ℝ} (K : 0≤k) : Bk k (cutoff*cutoff)<0.001 := by
  have P : cutoff*cutoff∈Set.Ioo (0:ℝ) 1 := by norm_num [cutoff,cutoffQ]
  have H := entropy_cap P
  unfold cap at H
  rw [log_mul cutoff0.ne' cutoff0.ne',cutoff_log] at H
  have Z : log (2:ℝ)<0.694 := by linarith [log_two_lt_d9]
  have K' := mul_nonneg K (mul_nonneg cutoff0.le cutoff0.le)
  unfold Bk
  norm_num [cutoff,cutoffQ] at H K' ⊢
  linarith only [H,K',Z]

private theorem gamma_sound : Holds gammaI sourceΓ := by
  have G : sourceΓ=((0.2224:ℚ):ℝ) := by
    norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
  rw [G]
  exact point_ok _
private theorem gamma0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]

def siteCheck (r : Row) (B : RowI) (X : QInterval) (slope intercept : ℚ) : Bool :=
  match fastA0Box X,atomSiteLower B.nA gammaI (point r.m) B.nK (point r.tau) B.nD B.nB
      (point r.eta) X with
  | some AX,some l => decide ((add (rmul (point slope) AX) (point intercept)).hi≤l)
  | _,_ => false

theorem siteCheck_sound {r : Row} {B : RowI} {X : QInterval} {x : ℝ} {slope intercept : ℚ}
    (M : (r.m:ℝ)∈Set.Ioo (0:ℝ) 1) (BR : rowIntervals r=some B) (HX : Holds X x)
    (H : siteCheck r B X slope intercept=true) :
    (slope:ℝ)*A0 x+(intercept:ℝ)≤pricedSite (r.m:ℝ) trueK (r.tau:ℝ) trueDelta (r.eta:ℝ) x := by
  unfold siteCheck at H
  split at H
  · next AX l EA EL =>
    obtain ⟨a,b,k,d,_⟩ := rowIntervals_actual_sound r M BR
    have L := atomSiteLower_sound a gamma_sound (point_ok r.m) k (point_ok r.tau) d b
      (point_ok r.eta) HX gamma0 EL
    have S := add_ok (rmul_ok (point_ok slope) (fastA0Box_sound HX EA)) (point_ok intercept)
    have Q := S.2.trans (Rat.cast_le.mpr (of_decide_eq_true H))
    simpa only [pricedSite,atomicSite,div_eq_mul_inv] using Q.trans L
  · contradiction

def siteCover (r : Row) (B : RowI) (slope intercept : ℚ) : ℕ→QInterval→Bool
  | 0,X => siteCheck r B X slope intercept
  | n+1,X => siteCheck r B X slope intercept ||
    (siteCover r B slope intercept n (left X) && siteCover r B slope intercept n (right X))

theorem siteCover_sound (n : ℕ) {r : Row} {B : RowI} {X : QInterval} {x : ℝ} {slope intercept : ℚ}
    (M : (r.m:ℝ)∈Set.Ioo (0:ℝ) 1) (BR : rowIntervals r=some B) (HX : Holds X x)
    (H : siteCover r B slope intercept n X=true) :
    (slope:ℝ)*A0 x+(intercept:ℝ)≤pricedSite (r.m:ℝ) trueK (r.tau:ℝ) trueDelta (r.eta:ℝ) x := by
  induction n generalizing X with
  | zero => exact siteCheck_sound M BR HX H
  | succ n ih =>
    rw [siteCover] at H
    rcases Bool.or_eq_true_iff.mp H with H|H
    · exact siteCheck_sound M BR HX H
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp H
      rcases box_cases HX with E|E
      · exact ih E T
      · exact ih E U

theorem tail_affine_lower {m k τ δ η β a slope intercept t c x : ℝ}
    (M : 0<m) (T : 0<τ) (K0 : 0≤k) (K1 : k≤0.6) (D0 : 0≤δ)
    (A : 0≤a) (X : x∈Set.Ioo (0:ℝ) 1) (Xd : x≤cutoff)
    (Root : (0.001:ℝ)<m^2*τ^2-δ*0.09)
    (t0 : 0≤t) (c0 : 0≤c)
    (Hs : slope≤2*a-β+t) (Hi : a+intercept≤c)
    (Payment : t*0.0142+c*cutoff≤(sourceΓ*(τ^2-δ*0.09/m^2)+η)*m) :
    slope*A0 x+intercept≤atomicSite a sourceΓ m k τ δ β η x := by
  have fee := original_D2_tail_constrained M T D0 (by norm_num : (0:ℝ)≤0.09)
    X.1 Xd cutoff1 (K1.trans cutoff_slope) ((cutoff_Bk K0).trans Root)
  have A0x : 0≤A0 x := by
    unfold A0
    rw [bitEntropy_eq_bin]
    exact div_nonneg (binEntropy_nonneg X.1.le X.2.le) X.1.le
  have E1 : A0 (1:ℝ)=0 := by simp [A0,bitEntropy_eq_bin]
  have B : 2*A0 x-1≤A0 (x*x) := by
    -- The size-biased entropy lower bound follows from the positive series at the origin.
    have L := FranklV22YZLatePairTailSeries.S29_two_atom_tail_lower (w:=1)
      (show x∈Set.Ioc (0:ℝ) 1 from ⟨X.1,X.2.le⟩) (show (1:ℝ)∈Set.Ioc 0 1 by norm_num)
      (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
    norm_num [E1] at L
    linarith only [L]
  have BX := mul_le_mul_of_nonneg_left B A
  have F := mul_le_mul_of_nonneg_left fee gamma0
  have Hx : x*A0 x=bitEntropy x := by unfold A0; field_simp [X.1.ne']
  have U := (entropy_cap X).trans ((entropy_cap_mono X ⟨cutoff0,cutoff1⟩ Xd).trans cutoff_cap)
  have P1 := mul_le_mul_of_nonneg_left U t0
  have P2 := mul_le_mul_of_nonneg_left Xd c0
  have Pay : t*A0 x+c≤(sourceΓ*(τ^2-δ*0.09/m^2)+η)*m/x := by
    apply (le_div_iff₀ X.1).2
    have J : (t*A0 x+c)*x=t*bitEntropy x+c*x := by rw [←Hx]; ring
    linarith only [J,P1,P2,Payment]
  have S := mul_le_mul_of_nonneg_right Hs A0x
  unfold atomicSite
  linear_combination BX+F+Pay+S+Hi


def tailCheck (r : Row) (B : RowI) (slope intercept : ℚ) : Bool :=
  let t := max 0 (slope-2*B.nA.lo+B.nB.hi)
  let c := max 0 (B.nA.hi+intercept)
  let rho := r.tau^2-B.nD.hi*0.09/r.m^2
  decide (B.nD.hi*0.09+0.001<r.m^2*r.tau^2 ∧
    t*0.0142+c*cutoffQ≤(0.2224*rho+r.eta)*r.m)

theorem tailCheck_sound {r : Row} {B : RowI} {slope intercept : ℚ} {x : ℝ}
    (Br : rowIntervals r=some B) (HC : admissible r=true) (H : tailCheck r B slope intercept=true)
    (X : x∈Set.Ioo (0:ℝ) 1) (Xd : x≤cutoff) :
    (slope:ℝ)*A0 x+(intercept:ℝ)≤pricedSite (r.m:ℝ) trueK (r.tau:ℝ) trueDelta (r.eta:ℝ) x := by
  obtain ⟨M,T,_,D0,_,A0,_,_,K0,K1⟩ := admissible_sound HC
  obtain ⟨A,Bb,K,D,_⟩ := rowIntervals_actual_sound r M Br
  unfold tailCheck at H
  let t : ℚ := max 0 (slope-2*B.nA.lo+B.nB.hi)
  let c : ℚ := max 0 (B.nA.hi+intercept)
  let rho : ℚ := r.tau^2-B.nD.hi*0.09/r.m^2
  have HH : B.nD.hi*0.09+0.001<r.m^2*r.tau^2 ∧
      t*0.0142+c*cutoffQ≤(0.2224*rho+r.eta)*r.m := of_decide_eq_true H
  have R : (0.001:ℝ)<(r.m:ℝ)^2*(r.tau:ℝ)^2-trueDelta*0.09 := by
    have V : (B.nD.hi:ℝ)*0.09+0.001<(r.m:ℝ)^2*(r.tau:ℝ)^2 := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific] using
        (Rat.cast_lt.mpr HH.1 : ((B.nD.hi*0.09+0.001:ℚ):ℝ)<((r.m^2*r.tau^2:ℚ):ℝ))
    have U := mul_le_mul_of_nonneg_right D.2 (by norm_num : (0:ℝ)≤0.09)
    linarith only [V,U]
  have hs : (slope:ℝ)≤2*indepWeight (r.m:ℝ)-beta/(r.m:ℝ)+(t:ℝ) := by
    have U : (slope:ℝ)-2*(B.nA.lo:ℝ)+(B.nB.hi:ℝ)≤(t:ℝ) := by
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] using
        (Rat.cast_le.mpr (le_max_right (0:ℚ) (slope-2*B.nA.lo+B.nB.hi)) :
          ((slope-2*B.nA.lo+B.nB.hi:ℚ):ℝ)≤(t:ℝ))
    linarith only [U,A.1,Bb.2]
  have hi : indepWeight (r.m:ℝ)+(intercept:ℝ)≤(c:ℝ) := by
    have U : (B.nA.hi:ℝ)+(intercept:ℝ)≤(c:ℝ) := by
      simpa only [Rat.cast_add] using
        (Rat.cast_le.mpr (le_max_right (0:ℚ) (B.nA.hi+intercept)) :
          ((B.nA.hi+intercept:ℚ):ℝ)≤(c:ℝ))
    linarith only [U,A.2]
  have RP : (rho:ℝ)≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2 := by
    change ((r.tau^2-B.nD.hi*0.09/r.m^2:ℚ):ℝ)≤_
    simp only [Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_mul,Rat.cast_ofScientific]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right D.2 (by norm_num)) (sq_nonneg _)) _
  have Hmain : (t:ℝ)*0.0142+(c:ℝ)*cutoff≤
      (sourceΓ*((r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)+(r.eta:ℝ))*(r.m:ℝ) := by
    have L : (t:ℝ)*0.0142+(c:ℝ)*cutoff≤(sourceΓ*(rho:ℝ)+(r.eta:ℝ))*(r.m:ℝ) := by
      have E : sourceΓ=((0.2224:ℚ):ℝ) := by
        norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
      rw [E]
      simpa only [cutoff,Rat.cast_add,Rat.cast_mul,Rat.cast_ofScientific] using
        (Rat.cast_le.mpr HH.2 : ((t*0.0142+c*cutoffQ:ℚ):ℝ)≤(((0.2224*rho+r.eta)*r.m:ℚ):ℝ))
    exact L.trans (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left RP gamma0) _) M.1.le)
  have P := tail_affine_lower M.1 T K0 K1 D0 A0 X Xd R
    (Rat.cast_nonneg.mpr (le_max_left (0:ℚ) _)) (Rat.cast_nonneg.mpr (le_max_left (0:ℚ) _))
    hs hi Hmain
  simpa only [pricedSite,atomicSite,div_eq_mul_inv] using P

def check (r : Row) (Q : QInterval) (slope intercept target : ℚ) (depth : ℕ) : Bool :=
  admissible r &&
    match rowIntervals r,fastA0Box Q with
    | some B,some AQ => tailCheck r B slope intercept &&
      siteCover r B slope intercept depth ⟨cutoffQ,1⟩ &&
        decide (target < (add (add (rmul (point slope) AQ) (point intercept)) B.nBase).lo)
    | _,_ => false

theorem actual_normalized_formula_from_tile_check {I : Type*} [Fintype I]
    (r : Row) (p x : I→ℝ) (q : ℝ) {Q : QInterval} (slope intercept target : ℚ) (depth : ℕ)
    (HQ : Holds Q q) (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (Fit : ∑ i,p i*A0 (x i)=A0 q) (Cap : (r.m:ℝ)*(∑ i,p i*(x i)⁻¹)≤1)
    (H : check r Q slope intercept target depth=true) :
    (target:ℝ)<normalizedFormula p x q trueK (r.tau:ℝ) trueDelta r.allowance (r.m:ℝ) := by
  unfold check at H
  obtain ⟨HC, H⟩ := Bool.and_eq_true_iff.mp H
  split at H
  · next B AQ BR HQr =>
    obtain ⟨Hmain,Hgap⟩ := Bool.and_eq_true_iff.mp H
    obtain ⟨HT,HS⟩ := Bool.and_eq_true_iff.mp Hmain
    obtain ⟨M,_,η0,_,_,A,_,_,_,_⟩ := admissible_sound HC
    obtain ⟨_,_,_,_,Base⟩ := rowIntervals_actual_sound r M BR
    have Aq := fastA0Box_sound HQ HQr
    have L := (Rat.cast_lt.mpr (of_decide_eq_true Hgap)).trans_le
      (add_ok (add_ok (rmul_ok (point_ok slope) Aq) (point_ok intercept)) Base).1
    apply strict_true_normalized_tile_of_affine_margin p x q (r.m:ℝ) trueK (r.tau:ℝ)
      trueDelta (r.eta:ℝ) (slope:ℝ) (intercept:ℝ) (target:ℝ) r.allowance P S X A η0 Fit Cap
    · intro i
      by_cases hd : x i≤cutoff
      · exact tailCheck_sound BR HC HT ⟨(X i).1, hd.trans_lt cutoff1⟩ hd
      · apply siteCover_sound depth M BR _ HS
        exact ⟨(lt_of_not_ge hd).le,by simpa only [Rat.cast_one] using (X i).2⟩
    · convert L using 1
      ring
  · contradiction


end FranklV22YZLateS30Outer001DirectedAffine
#print axioms FranklV22YZLateS30Outer001DirectedAffine.siteCover_sound
#print axioms FranklV22YZLateS30Outer001DirectedAffine.tail_affine_lower

#print axioms FranklV22YZLateS30Outer001DirectedAffine.actual_normalized_formula_from_tile_check
