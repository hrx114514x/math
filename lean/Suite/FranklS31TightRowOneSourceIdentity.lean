import Suite.FranklS31TightRowOne
import Suite.FranklS31ActualTileReduction

namespace FranklS31TightRowOne
open FranklS31Directed
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31ActualTileReduction (gram)
open FranklS31ActualNorm (scale fit)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin sourceS histPrice)
open FranklV10MaskedConstants (bitEntropy)
open Real Finset

@[simp] theorem rat_real (p : ℚ) (f : Nat→ℝ) : (C p).real f=(p:ℝ) := rfl
@[simp] theorem add_real (a b : E) (f : Nat→ℝ) : (a+b).real f=a.real f+b.real f := rfl
@[simp] theorem sub_real (a b : E) (f : Nat→ℝ) : (a-b).real f=a.real f-b.real f := rfl
@[simp] theorem mul_real (a b : E) (f : Nat→ℝ) : (a*b).real f=a.real f*b.real f := rfl
@[simp] theorem div_real (a b : E) (f : Nat→ℝ) : (a/b).real f=a.real f/b.real f := rfl
@[simp] theorem nat_real (n : ℕ) (f : Nat→ℝ) : ((@OfNat.ofNat E n _)).real f=(n:ℝ) := by
  change ((n:ℚ):ℝ)=(n:ℝ)
  exact Rat.cast_natCast n
@[simp] theorem zero_real (f : Nat→ℝ) : (0:E).real f=0 := by
  change ((0:ℚ):ℝ)=0
  norm_num
@[simp] theorem one_real (f : Nat→ℝ) : (1:E).real f=1 := by
  change ((1:ℚ):ℝ)=1
  norm_num
@[simp] theorem two_real (f : Nat→ℝ) : (2:E).real f=2 := by
  change ((2:ℚ):ℝ)=2
  norm_num
@[simp] theorem neg_real (a : E) (f : Nat→ℝ) : (-a).real f= -a.real f := by
  change ((0:E)-a).real f=_
  rw [sub_real,zero_real,zero_sub]

theorem A0_real (a : E) (f : Nat→ℝ) : (a0 a).real f=A0 (a.real f) := by
  unfold a0 A0 ent
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  simp only [div_real,sub_real,mul_real,neg_real,zero_real,one_real,two_real,nat_real,Expr.real]
  ring

theorem V_real (a : E) (f : Nat→ℝ) :
    (V a).real f=FranklS31ActualFeatureSeries.V (a.real f) := by
  unfold V FranklS31ActualFeatureSeries.V
  simp only [div_real,mul_real,neg_real,sub_real,zero_real,one_real,two_real,nat_real,Expr.real,zero_sub]

theorem feature_real (a : E) (f : Nat→ℝ) : (feat a).real f=rateFeature (a.real f) := by
  unfold feat rateFeature FranklS31ActualFeatureSeries.alpha
  simp only [add_real,sub_real,A0_real,mul_real,rat_real,Expr.real]
  norm_num

theorem M_real (f : Nat→ℝ) : M.real f=histPrice := by
  unfold M histPrice time nu A FranklV22YZEarlyRawTransfer.sourceA
    FranklV22YZEarlyRawTransfer.sourceν FranklV22YZEarlyRawTransfer.sourceΓ
    FranklV22YZEarlyRawTransfer.sourceT sourceS
  have E (a : E) : (ent a).real f=bitEntropy (a.real f) := by
    unfold ent
    rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    simp only [sub_real,neg_real,mul_real,zero_real,one_real,two_real,nat_real,Expr.real]
    ring
  simp only [sub_real,add_real,div_real,mul_real,neg_real,zero_real,one_real,rat_real,Expr.real,E]
  norm_num
  have hh : log (1/2:ℝ) = -log 2 := by
    rw [show (1:ℝ)/2=(2:ℝ)⁻¹ by ring,log_inv]
  rw [hh,neg_neg]

theorem penalty_real (a : E) (f : Nat→ℝ) : (P a).real f=pen (a.real f) := by
  unfold P pen scale tailPoly
  simp only [mul_real,sub_real,add_real,rat_real,zero_real,one_real,two_real,nat_real,V_real,M_real,Finset.sum_range_succ]
  norm_num [fit]
  ring <;> simp

/-- The arithmetic expression for the paid scalar uses exactly the
source's size-biased entropy weight, feature and negative Gram. -/
theorem stress_matches_source_components (f : Nat→ℝ) :
    stress.real f =
    let x := f 1
    let y := f 2
    let w := (A0 (f 0)-A0 y)/(A0 x-A0 y)
    z.real f*((fixed (.coord 0)).real f+
      w*(site (.coord 1) (commonLow (.coord 1))).real f+
      (1-w)*(site (.coord 2) (commonHigh (.coord 2))).real f+
      w*(1-w)*gram x y+
      FranklS31FeatureGram.reciprocalPoly FranklS31FeatureGram.s31HighN (0.0099923:ℝ)
        (w*rateFeature x+(1-w)*rateFeature y-0.1035)) := by
  unfold stress numerator price gram FranklS31FeatureGram.reciprocalPoly sq
  simp only [mul_real,div_real,sub_real,add_real,rat_real,zero_real,one_real,two_real,nat_real,A0_real,penalty_real,feature_real,
    Expr.real]
  unfold FranklS31FeatureGram.s31HighN
  norm_num [pow_two]

end FranklS31TightRowOne
#print axioms FranklS31TightRowOne.stress_matches_source_components
