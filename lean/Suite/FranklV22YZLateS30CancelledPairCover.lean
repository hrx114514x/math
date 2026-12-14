import Suite.FranklV22YZLatePairTailSeries
import Suite.FranklV22YZLateS30Outer001DirectedAffine
import Suite.FranklV22YZLateFastRawCached
import Suite.FranklV22YZLateFastHybridCompactCover
import Suite.FranklV22YZLateActualFittedEndpointDispatch

set_option maxRecDepth 20000
set_option maxHeartbeats 500000
namespace FranklV22YZLateS30CorrectionMonotone
open Real Set Finset Filter
open scoped Topology BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateSizeBiasedTwoPoint (site shiftedCoef size_biased_pair_limit)
open FranklV22ShiftEntropySeries (coef_nonneg)

noncomputable def correction (x : ℝ) : ℝ := A0 (x*x)-2*A0 x

private theorem coord_polynomial_mono {a b : ℝ} (A : 0≤a) (AB : a≤b) (B : b≤1) :
    2*a-a^2≤2*b-b^2 := by
  have H := mul_nonneg (sub_nonneg.mpr AB) (show 0≤2-a-b by linarith only [AB,B])
  nlinarith only [H]

theorem correction_mono : MonotoneOn correction (Set.Ioc (0:ℝ) 1) := by
  intro x X y Y XY
  have U : (1:ℝ)∈Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have G (a : ℝ) (A : a∈Set.Ioc (0:ℝ) 1) := ((size_biased_pair_limit A A).sub
    (((size_biased_pair_limit A U).const_mul (2:ℝ))))
  simp only [mul_one] at G
  refine le_of_tendsto_of_tendsto (G x X) (G y Y) (Eventually.of_forall (fun n=>?_))
  have E (u : ℝ) :
    (site u+site u-∑ i∈range n,shiftedCoef i*(u*u)^i)-
      2*(site u+site 1-∑ i∈range n,shiftedCoef i*u^i)=
      -2*site 1+∑ i∈range n,shiftedCoef i*(2*u^i-(u^i)^2) := by
    calc
      _ = -2*site 1+(2*(∑ i∈range n,shiftedCoef i*u^i)-
          ∑ i∈range n,shiftedCoef i*(u*u)^i) := by ring
      _ = _ := by
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [mul_pow,pow_two]
        ring
  change (site x+site x-∑ i∈range n,shiftedCoef i*(x*x)^i)-
      2*(site x+site 1-∑ i∈range n,shiftedCoef i*x^i) ≤
      (site y+site y-∑ i∈range n,shiftedCoef i*(y*y)^i)-
      2*(site y+site 1-∑ i∈range n,shiftedCoef i*y^i)
  rw [E x,E y]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (coef_nonneg _)
  exact coord_polynomial_mono (pow_nonneg X.1.le _) (pow_le_pow_left₀ X.1.le XY _)
    (pow_le_one₀ Y.1.le Y.2)
end FranklV22YZLateS30CorrectionMonotone
#print axioms FranklV22YZLateS30CorrectionMonotone.correction_mono

namespace FranklV22YZLateS30CancelledPairCell
open Real Set FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateS30CorrectionMonotone
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateOuterMixedBoxes (mixedPriceLower mixedPriceLower_sound)
open FranklV22YZLateFastRawCached (Axis weightFrom rawPair rawPair_eq mkAxis)
open FranklV22YZLateFastRawWeight (weightBox weightBox_sound)
open FranklV22YZLateFastRawGram (exactGramPairEvalLower_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms atomicSite)
open FranklV22YZEarlyTangent (A0)

def lowSite (r : Row) (B : RowI) (X : QInterval) : Option ℚ := do
  if 0<r.m ∧ 0<X.lo then
    let e ← fastA0Box (point (X.lo*X.lo))
    let d ← fastA0Box (point X.lo)
    let z ← fastA0Box (sqI X)
    let p ← mixedPriceLower (rdiv X (point r.m)) (sub z B.nK) (point r.tau)
      (point 0.09) B.nD (point r.m)
    return (rmul B.nA (point (e.lo-2*d.hi))).lo+(rmul gammaI (point p)).lo+
      (rdiv (rmul (point r.eta) (point r.m)) X).lo
  else none

def cache (r : Row) (B : RowI) (X : QInterval) : Axis :=
  {mkAxis r B X with site := lowSite r B X}

def correctedRowI (B : RowI) (AQ : QInterval) : RowI :=
  {B with nBase := add B.nBase (rmul (sub (rmul (point 2) B.nA) B.nB) AQ)}

def pass (B : RowI) (AQ : QInterval) (target : ℚ) (X Y : QInterval) (ax ay : Axis) : Bool :=
  match rawPair (correctedRowI B AQ) (some AQ) X Y ax ay with
  | some z=>decide (target<z)
  | none=>false

private theorem gamma_ok : Holds gammaI sourceΓ := by
  rw [show sourceΓ=((0.2224:ℚ):ℝ) by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]]
  exact point_ok _
private theorem gamma0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]

theorem lowSite_sound {r : Row} {B : RowI} {X : QInterval} {x : ℝ} {v : ℚ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (R : rowIntervals r=some B) (X0 : x∈Ioc (0:ℝ) 1) (HX : Holds X x)
    (H : lowSite r B X=some v) :
    (v:ℝ)≤atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (2*indepWeight (r.m:ℝ)) (r.eta:ℝ) x := by
  obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M R
  unfold lowSite at H
  split at H
  · next hp =>
    cases E : fastA0Box (point (X.lo*X.lo)) with
    | none => simp [E,Option.bind] at H
    | some e =>
      cases D : fastA0Box (point X.lo) with
      | none => simp [E,D,Option.bind] at H
      | some f =>
        cases Z : fastA0Box (sqI X) with
        | none => simp [E,D,Z,Option.bind] at H
        | some z =>
          cases P : mixedPriceLower (rdiv X (point r.m)) (sub z B.nK) (point r.tau)
              (point 0.09) B.nD (point r.m) with
          | none => simp [E,D,Z,P,Option.bind] at H
          | some p =>
            simp [E,D,Z,P,Option.bind] at H
            have F0 := (fastA0Box_sound (point_ok _) E).1
            have U0 := (fastA0Box_sound (point_ok _) D).2
            push_cast at F0
            have Q : ((e.lo-2*f.hi:ℚ):ℝ)≤correction x := by
              push_cast
              apply le_trans _ (correction_mono ⟨Rat.cast_pos.mpr hp.2,HX.1.trans X0.2⟩ X0 HX.1)
              unfold correction
              linarith only [F0,U0]
            have S := (rmul_ok a (point_ok (e.lo-2*f.hi))).1.trans (mul_le_mul_of_nonneg_left Q A0')
            have BZ := fastA0Box_sound (sqI_ok HX) Z
            simp only [pow_two] at BZ
            have MP := mixedPriceLower_sound (rdiv_ok HX (point_ok r.m) hp.1)
              (sub_ok BZ k) (point_ok r.tau) (point_ok 0.09) d (point_ok r.m)
              (div_pos X0.1 M.1) P
            rw [Rat.cast_ofScientific] at MP
            have G := (rmul_ok gamma_ok (point_ok p)).1.trans (mul_le_mul_of_nonneg_left MP gamma0)
            have F := (rdiv_ok (rmul_ok (point_ok r.eta) (point_ok r.m)) HX hp.2).1
            rw [←H]
            push_cast
            unfold correction at S
            unfold atomicSite
            linarith only [S,G,F]
  · contradiction

theorem pass_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval}
    {t : ℚ} {q x y w : ℝ} (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (R : rowIntervals r=some B) (AQ0 : fastA0Box Q=some AQ) (HQ : Holds Q q)
    (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (H : pass B AQ t X Y (cache r B X) (cache r B Y)=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  unfold pass rawPair at H
  cases F : lowSite r B X with
  | none => simp [cache,F,Option.bind] at H
  | some f =>
    cases G : lowSite r B Y with
    | none => simp [cache,F,G,Option.bind] at H
    | some g =>
      simp [cache,F,G,Option.bind] at H
      obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M R
      let ca := indepWeight (r.m:ℝ)
      let cb := beta/(r.m:ℝ)
      let e := offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2
      have FITS := (fastA0Box_sound HQ AQ0)
      have C := (add_ok c (rmul_ok (sub_ok (rmul_ok (point_ok 2) a) b) FITS)).1
      rw [Rat.cast_ofNat] at C
      have CC : ((correctedRowI B AQ).nBase.lo:ℝ)≤
          sourceΓ*(trueK-(r.tau:ℝ)^2)-(e-(2*ca-cb)*A0 q)-(r.eta:ℝ) := by
        change ((add B.nBase (rmul (sub (rmul (point 2) B.nA) B.nB) AQ)).lo:ℝ)≤_
        linarith only [C]
      have WE : weightFrom (some AQ) ((cache r B X).coord) ((cache r B Y).coord) = weightBox Q X Y := by
        rw [←AQ0]
        rfl
      have L := exactGramPairEvalLower_sound a A HX HY (weightBox_sound HQ HX HY W FIT)
        X0 Y0 W (lowSite_sound M A R X0 HX F) (lowSite_sound M A R Y0 HY G) CC
      have hL : t < FranklV22YZLateFastRawGram.exactGramPairEvalLower B.nA X Y (weightBox Q X Y)
          (correctedRowI B AQ).nBase.lo f g := by
        have P : t < FranklV22YZLateFastRawGram.exactGramPairEvalLower B.nA X Y
            (weightFrom (some AQ) (cache r B X).coord (cache r B Y).coord)
            (correctedRowI B AQ).nBase.lo f g := H
        rwa [WE] at P
      have E : twoAtoms ca sourceΓ (r.m:ℝ) trueK (r.tau:ℝ) trueDelta
          (2*ca) (r.eta:ℝ) (e-(2*ca-cb)*A0 q) x y w = genuinePaidPair r x y w := by
        unfold genuinePaidPair
        unfold twoAtoms
        rw [←FIT]
        ring
      rw [←E]
      exact (Rat.cast_lt.mpr hL).trans_le L
end FranklV22YZLateS30CancelledPairCell
#print axioms FranklV22YZLateS30CancelledPairCell.pass_sound

namespace FranklV22YZLateS30CancelledPairCover
open Real Set FranklV22YZIntervals 
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateFastRawCached (Axis)
open FranklV22YZLateS30CancelledPairCell (pass cache pass_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZLateS30Outer001TileParameters (admissible admissible_sound)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
def cover (r : Row) (B : RowI) (AQ : QInterval) (target : ℚ) :
    ℕ → QInterval → QInterval → Axis → Axis → Bool
  | 0,X,Y,ax,ay=>pass B AQ target X Y ax ay
  | n+1,X,Y,ax,ay=>pass B AQ target X Y ax ay ||
    (if Y.hi-Y.lo ≤ X.hi-X.lo then
        cover r B AQ target n (left X) Y (cache r B (left X)) ay &&
        cover r B AQ target n (right X) Y (cache r B (right X)) ay
     else
        cover r B AQ target n X (left Y) ax (cache r B (left Y)) &&
        cover r B AQ target n X (right Y) ax (cache r B (right Y)))

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {Q AQ : QInterval} {t : ℚ} {q x y w : ℝ}
    (R : rowIntervals r=some B) (H : admissible r=true) (EAQ : fastA0Box Q=some AQ) (HQ : Holds Q q)
    {X Y : QInterval} (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (C : cover r B AQ t n X Y (cache r B X) (cache r B Y)=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨M,_,_,_,_,A,_,_,_,_⟩ := admissible_sound H
  have leaf : ∀ {X Y : QInterval}, Holds X x → Holds Y y →
      pass B AQ t X Y (cache r B X) (cache r B Y)=true →
      (t:ℝ)<genuinePaidPair r x y w := by
    intro X Y HX HY F
    exact pass_sound M A R EAQ HQ HX HY X0 Y0 W FIT F
  induction n generalizing X Y with
  | zero => exact leaf HX HY C
  | succ n ih =>
    rw [cover] at C
    rcases Bool.or_eq_true_iff.mp C with F|F
    · exact leaf HX HY F
    · split at F
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp F
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp F
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

def check (r : Row) (Q : QInterval) (target : ℚ) (depth : ℕ) : Bool :=
  admissible r &&
    match rowIntervals r,fastA0Box Q with
    | some B,some AQ =>
      let X : QInterval := ⟨cutoffQ,Q.hi⟩
      let Y : QInterval := ⟨Q.lo,1⟩
      cover r B AQ target depth X Y (cache r B X) (cache r B Y)
    | _,_=>false

theorem check_sound (n : ℕ) {r : Row} {Q : QInterval} {t : ℚ} {q x y w : ℝ}
    (HQ : Holds Q q) (Q0 : q∈Ioc (0:ℝ) 1) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (XY : x≤y) (CX : (cutoffQ:ℝ)≤x) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) (C : check r Q t n=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨Xq,qY⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W FIT
  have HX : Holds ⟨cutoffQ,Q.hi⟩ x := ⟨CX,Xq.trans HQ.2⟩
  have HY : Holds ⟨Q.lo,1⟩ y := ⟨HQ.1.trans qY,by simpa only [Rat.cast_one] using Y0.2⟩
  unfold check at C
  obtain ⟨H,C⟩ := Bool.and_eq_true_iff.mp C
  split at C
  · next B AQ R EAQ => exact cover_sound n R H EAQ HQ HX HY X0 Y0 W FIT C
  · contradiction


end FranklV22YZLateS30CancelledPairCover
#print axioms FranklV22YZLateS30CancelledPairCover.check_sound
