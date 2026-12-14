import Suite.FranklV22ShiftRatLog
import Suite.FranklV22YZLateAtomBox
import Suite.FranklV22YZLateActualPairDerivative
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateFastDirectedCoordinate
open Real Set
open FranklV22YZIntervals
open FranklV22ShiftRatLog (ratPartial tail base shift normalized)
open FranklV10MaskedLogCertificate (oddPartial oddTerm oddTailBound log_enclosure_of_one_le)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZEarlyActualJet
open FranklV22YZLateActualPairDerivative (coordDerivative)

def log2lo : ℚ := 0.6931471803
def log2hi : ℚ := 0.6931471808

def horner9 (z : ℚ) : ℚ :=
  let u := z*z
  2*z*(1+u*(1/3+u*(1/5+u*(1/7+u*(1/9+u*(1/11+u*(1/13+u*(1/15+u*(1/17:ℚ)))))))))

theorem horner9_eq (z : ℚ) : horner9 z=ratPartial z 9 := by
  rw [horner9,ratPartial]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num <;> ring


def fastLogPoint (x : ℚ) : Option QInterval :=
  let t := shift x
  let v := x/(2:ℚ)^t
  if 0<x ∧ 1≤v then
    let z := base v
    let p := horner9 z
    let s := tail z 9
    if 0≤t then some ⟨p+(t:ℚ)*log2lo,p+s+(t:ℚ)*log2hi⟩
    else some ⟨p+(t:ℚ)*log2hi,p+s+(t:ℚ)*log2lo⟩
  else none

private theorem exact_base9 (v : ℚ) (V : 1≤v) :
    ((ratPartial (base v) 9:ℚ):ℝ)≤log (v:ℝ) ∧
      log (v:ℝ)≤((ratPartial (base v) 9+tail (base v) 9:ℚ):ℝ) := by
  have W := log_enclosure_of_one_le (show (1:ℝ)≤(v:ℝ) from by exact_mod_cast V) 9
  have L : ((ratPartial (base v) 9:ℚ):ℝ)=oddPartial (((v:ℝ)-1)/((v:ℝ)+1)) 9 := by
    unfold ratPartial base oddPartial oddTerm
    push_cast
    rfl
  have P : ((tail (base v) 9:ℚ):ℝ)=oddTailBound (((v:ℝ)-1)/((v:ℝ)+1)) 9 := by
    unfold tail base oddTailBound
    push_cast
    rfl
  simpa only [Rat.cast_add,L,P] using W

theorem fastLogPoint_sound {x : ℚ} {B : QInterval} (H : fastLogPoint x=some B) :
    Holds B (log (x:ℝ)) := by
  unfold fastLogPoint at H
  dsimp only at H
  split at H
  · next X =>
    let t := shift x
    let v := x/(2:ℚ)^t
    have W := exact_base9 v X.2
    simp only [Rat.cast_add] at W
    have L : ((log2lo:ℚ):ℝ)≤log (2:ℝ) := by
      simpa only [log2lo,Rat.cast_ofScientific] using log_two_gt_d9.le
    have U : log (2:ℝ)≤((log2hi:ℚ):ℝ) := by
      simpa only [log2hi,Rat.cast_ofScientific] using log_two_lt_d9.le
    have E : log (x:ℝ)=log (v:ℝ)+(t:ℝ)*log 2 := by
      have P : (0:ℝ)<(x:ℝ) := Rat.cast_pos.mpr X.1
      unfold v
      push_cast
      rw [log_div P.ne' (zpow_ne_zero _ (by norm_num)),log_zpow]
      ring
    split at H
    · next T =>
      injection H with EQ
      cases EQ
      have T' : 0≤(t:ℝ) := by exact_mod_cast T
      unfold Holds
      simp only [horner9_eq]
      push_cast
      rw [E]
      constructor
      · exact add_le_add W.1 (mul_le_mul_of_nonneg_left L T')
      · exact add_le_add W.2 (mul_le_mul_of_nonneg_left U T')
    · next T =>
      injection H with EQ
      cases EQ
      have T' : (t:ℝ)≤0 := by exact_mod_cast (le_of_not_ge T)
      unfold Holds
      simp only [horner9_eq]
      push_cast
      rw [E]
      exact ⟨add_le_add W.1 (mul_le_mul_of_nonpos_left U T'),
        add_le_add W.2 (mul_le_mul_of_nonpos_left L T')⟩
  · contradiction

def fastA0Point (x : ℚ) : Option QInterval := do
  if x=1 then return point 0
  else if 0<x ∧ x<1 then
    let X ← fastLogPoint x
    let Y ← fastLogPoint (1-x)
    let a := (1-x)/x
    return ⟨-X.hi-a*Y.hi,-X.lo-a*Y.lo⟩
  else none

theorem fastA0Point_sound {x : ℚ} {B : QInterval} (H : fastA0Point x=some B) : Holds B (A0 (x:ℝ)) := by
  unfold fastA0Point at H
  split at H
  · next E =>
    subst x
    have EQ : point 0=B := Option.some.inj H
    rw [←EQ,Rat.cast_one,show A0 (1:ℝ)=0 by simp [A0,bitEntropy_eq_bin]]
    exact ⟨by norm_num [point],by norm_num [point]⟩
  · split at H
    · next P =>
      cases X : fastLogPoint x <;> simp [X,Option.bind] at H
      rename_i a
      cases Y : fastLogPoint (1-x) <;> simp [Y,Option.bind] at H
      rename_i b
      obtain rfl := H
      have x0 : 0<(x:ℝ) := Rat.cast_pos.mpr P.1
      have x1 : (x:ℝ)<1 := by exact_mod_cast P.2
      have F := fastLogPoint_sound X
      have G : Holds b (log (1-(x:ℝ))) := by
        simpa only [Rat.cast_sub,Rat.cast_one] using fastLogPoint_sound Y
      unfold Holds
      push_cast
      have J : A0 (x:ℝ)=-log (x:ℝ)-(1-(x:ℝ))/(x:ℝ)*log (1-(x:ℝ)) := by
        unfold A0
        rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        unfold negMulLog
        field_simp [x0.ne'] <;> ring
      rw [J]
      have N := div_nonneg (sub_nonneg.mpr x1.le) x0.le
      exact ⟨sub_le_sub (neg_le_neg F.2) (mul_le_mul_of_nonneg_left G.2 N),
        sub_le_sub (neg_le_neg F.1) (mul_le_mul_of_nonneg_left G.1 N)⟩
    · contradiction

def fastA0Box (X : QInterval) : Option QInterval := do
  if 0<X.lo ∧ X.lo≤X.hi ∧ X.hi≤1 then
    let L ← fastA0Point X.hi
    let U ← fastA0Point X.lo
    return ⟨L.lo,U.hi⟩
  else none

theorem fastA0Box_sound {X B : QInterval} {x : ℝ} (HX : Holds X x) (H : fastA0Box X=some B) :
    Holds B (A0 x) := by
  unfold fastA0Box at H
  split at H
  · next P =>
    cases L : fastA0Point X.hi <;> simp [L,Option.bind] at H
    rename_i a
    cases U : fastA0Point X.lo <;> simp [U,Option.bind] at H
    rename_i b
    obtain rfl := H
    have L0 : (X.lo:ℝ)∈Ioc (0:ℝ) 1 :=
      ⟨Rat.cast_pos.mpr P.1,by exact_mod_cast (P.2.1.trans P.2.2)⟩
    have U0 : (X.hi:ℝ)∈Ioc (0:ℝ) 1 :=
      ⟨L0.1.trans_le (Rat.cast_le.mpr P.2.1),by exact_mod_cast P.2.2⟩
    have R : x∈Ioc (0:ℝ) 1 := ⟨L0.1.trans_le HX.1,HX.2.trans U0.2⟩
    exact ⟨(fastA0Point_sound L).1.trans (A0_antitone_closed R U0 HX.2),
      (A0_antitone_closed L0 R HX.1).trans (fastA0Point_sound U).2⟩
  · contradiction

def fastLogBox (X : QInterval) : Option QInterval := do
  if 0<X.lo then
    let L ← fastLogPoint X.lo
    let U ← fastLogPoint X.hi
    return ⟨L.lo,U.hi⟩
  else none

theorem fastLogBox_sound {X B : QInterval} {x : ℝ} (HX : Holds X x) (H : fastLogBox X=some B) :
    Holds B (log x) := by
  unfold fastLogBox at H
  split at H
  · next P =>
    cases L : fastLogPoint X.lo <;> simp [L,Option.bind] at H
    rename_i a
    cases U : fastLogPoint X.hi <;> simp [U,Option.bind] at H
    rename_i b
    obtain rfl := H
    have x0 := (Rat.cast_pos.mpr P).trans_le HX.1
    exact ⟨(fastLogPoint_sound L).1.trans (log_le_log (Rat.cast_pos.mpr P) HX.1),
      (log_le_log x0 HX.2).trans (fastLogPoint_sound U).2⟩
  · contradiction

def fastCoordDerivBox (X : QInterval) : Option QInterval := do
  if 0<(sqI X).lo then
    let L ← fastLogBox (sub (point 1) X)
    return rdiv L (sqI X)
  else none

theorem fastCoordDerivBox_sound {X V : QInterval} {x : ℝ}
    (H : Holds X x) (E : fastCoordDerivBox X=some V) :
    Holds V (coordDerivative x) := by
  unfold fastCoordDerivBox at E
  split at E
  · next P =>
    cases F : fastLogBox (sub (point 1) X) with
    | none=>simp [F] at E
    | some l=>
      have J : rdiv l (sqI X)=V := by simpa [F] using E
      rw [←J]
      have Z := fastLogBox_sound (sub_ok (point_ok 1) H) F
      simpa only [Rat.cast_one,coordDerivative] using rdiv_ok Z (sqI_ok H) P
  · contradiction

end FranklV22YZLateFastDirectedCoordinate
#print axioms FranklV22YZLateFastDirectedCoordinate.fastA0Box_sound
