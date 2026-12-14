import Suite.FranklV22YZB23K7LowCompact
namespace FranklV22YZB23K7ActualLowBlock
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB23K7LowCompact (box box_sound)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K6ActualMomentFull (original_w_bounds)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZB21K2Whole (original_K2_full_base_slice)
open FranklV22YZEarlyRawTransfer (sourceS)

def Xb : QInterval := ⟨0.099,0.101⟩
def Qb : QInterval := ⟨0.6499,0.6501⟩
def pass (X Q : QInterval) : Bool :=
  match box X Q with
  | none => false
  | some J => decide ((0.000000047323:ℚ)<J.lo)

theorem cert : pass Xb Qb=true := by native_decide

theorem literal_intercept {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    (0.000075:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q := by
  have W := (original_w_bounds Q).2
  change w q<0.21 at W
  have H := original_K2_full_base_slice ⟨Q.1,by linarith [Q.2]⟩
  have T := (div_lt_div_iff_of_pos_right (by norm_num [sourceS] : 0<sourceS^2)).mpr H
  norm_num [sourceS] at T ⊢
  linarith only [T,W]

theorem pass_sound {X Q : QInterval} {x q : ℝ} (XH : Holds X x) (QH : Holds Q q)
    (QR : q∈Icc (0.629:ℝ) 0.700) (XP : 0<x) (XQ : x≤q)
    (H : pass X Q=true) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  unfold pass at H
  cases E : box X Q with
  | none => simp [E] at H
  | some J =>
    rw [E,decide_eq_true_eq] at H
    have L := (box_sound E XH QH QR XP XQ).1
    have K := ((Rat.cast_lt (K:=ℝ)).mpr H).trans_le L
    norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat] at K
    linarith only [K,literal_intercept QR]

theorem actual_K7_low_compact_B45 {q x : ℝ}
    (Q : q∈Icc (0.6499:ℝ) 0.6501) (X : x∈Icc (0.099:ℝ) 0.101) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  have QH : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have XH : Holds Xb x := ⟨by exact_mod_cast X.1,by exact_mod_cast X.2⟩
  exact pass_sound XH QH ⟨by linarith [Q.1],by linarith [Q.2]⟩
    (by linarith [X.1]) (by linarith [X.2,Q.1]) cert
end FranklV22YZB23K7ActualLowBlock
#print axioms FranklV22YZB23K7ActualLowBlock.actual_K7_low_compact_B45

