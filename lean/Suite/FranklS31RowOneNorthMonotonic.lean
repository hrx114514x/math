import Suite.FranklS31RowOneOuterBox

namespace FranklS31RowOneNorthMonotonic
open Set Real
open FranklS31Directed FranklS31CenteredBox FranklS31CenteredDerivative
  FranklS31CenteredRectangle FranklS31RowOneOuterBox
open FranklS31TightRowOne (E C a0 stress fixed site commonLow commonHigh m z M k tau eta
  hdelta shiftD energy sub_real mul_real div_real add_real rat_real A0_real neg_real)
open FranklS31FeatureGram FranklS31ActualSmallTail
open FranklV22YZEarlyTangent (A0)
open FranklS31SevenSingleton FranklS31OriginalDebitDifference
open FranklS31InsideFittedBand (mass_eval fixedE βE centerQ)
open FranklS31TwoRateWeight

set_option maxHeartbeats 1000000

private theorem signed_realScore_actual (p : ℚ) (x y : ℝ)
    (hl : 0<lowBranch.real (outerEnv p x y))
    (hh : 0<highBranch.real (outerEnv p x y)) :
    realScore p x y=actualPair 0 (p:ℝ) x y := by
  have hx : 0<branchR 0 x := hl
  have hy : branchR 0 y<0 := by
    have H : 0< -branchR 0 y := by
      simpa only [lowBranch,highBranch,FranklS31TightRowOne.branchY,neg_real] using hh
    exact neg_pos.mp H
  have sx : (site (.coord 1) (commonLow (.coord 1))).real (outerEnv p x y)=actualSite 0 x := by
    rw [actualSite,if_pos hx.le]
    rfl
  have sy : (site (.coord 2) (commonHigh (.coord 2))).real (outerEnv p x y)=actualSite 0 y := by
    rw [actualSite,if_neg (not_le.mpr hy)]
    rfl
  have hc : centerQ (0:Fin 7)=(0.1035:ℚ) := by
    unfold centerQ
    change ((0.094:ℚ)+0.113)/2=0.1035
    norm_num
  have eh : FranklS31CenteredFullQ.fixedBase=fixedE (0:Fin 7) := by
    unfold FranklS31CenteredFullQ.fixedBase fixedE FranklS31InsideFittedBand.priceE
    rw [hc]
    rfl
  have f : (fixed (.coord 0)).real (outerEnv p x y)=constR (fixedE 0)+constR βE*A0 (p:ℝ) := by
    have H := FranklS31CenteredFullQ.fixed_eval p x y
    rw [eh] at H
    exact H
  have hξ : ((stripe (0:Fin 7)).ξ:ℝ)=0.0099923 := by
    change ((0.0099923:ℚ):ℝ)=0.0099923
    norm_num
  have hcenter : (centerQ (0:Fin 7):ℝ)=0.1035 := by rw [hc]; norm_num
  rw [←realScore_eval,FranklS31TightRowOne.stress_matches_source_components]
  unfold actualPair rowPair twoRateWeight
  dsimp only
  rw [f,sx,sy,hξ,hcenter]
  rfl


theorem row1_signed_y_derivative (p : ℚ) {x y : ℝ}
    (xp : 0 < x) (xy : x < y) (y1 : y < 1) :
    HasDerivAt (realScore p x) (DY.real (outerEnv p x y)) y := by
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨xp,xy.trans y1⟩
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨xp.trans xy,y1⟩
  have hD : A0 x ≠ A0 y := ne_of_gt
    (A0_anti_Ioc ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ xy)
  have Sy : HasDerivAt (realSite false) (siteDerivative false y) y :=
    site_derivative (M.real rhoZero) (energy.real rhoZero) (eta.real rhoZero) (m.real rhoZero)
      (commonConstrained (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero)) hy
      (commonConstrained_derivative (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero) hy)
  have Y := pair_y_derivative ((fixed (C p)).real rhoZero) (A0 p) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative false) hx hy hD Sy
  rw [DY,partial_eval]
  exact Y.const_mul _

/-- Relative to a certified lower boundary, only the signed y derivative
and original branches are required; no transverse derivative or hinge check. -/
theorem row1_signed_actual_endpoint (p : ℚ) {x c d y : ℝ}
    (xp : 0 < x) (xc : x < c) (d1 : d < 1) (hy : y ∈ Icc c d)
    (lo : ∀ t ∈ Icc c d, 0 < lowBranch.real (outerEnv p x t))
    (hi : ∀ t ∈ Icc c d, 0 < highBranch.real (outerEnv p x t))
    (sign : ∀ t ∈ Icc c d, 0 ≤ DY.real (outerEnv p x t)) :
    actualPair 0 (p:ℝ) x c ≤ actualPair 0 (p:ℝ) x y := by
  have hc : c ∈ Icc c d := ⟨le_rfl,hy.1.trans hy.2⟩
  obtain ⟨u,hu,ee⟩ := membrane_secant hy hc
    (fun t ht => row1_signed_y_derivative p xp (xc.trans_le ht.1) (ht.2.trans_lt d1))
  have nn := mul_nonneg (sign u hu) (sub_nonneg.mpr hy.1)
  rw [signed_realScore_actual p x y (lo y hy) (hi y hy),
    signed_realScore_actual p x c (lo c hc) (hi c hc)] at ee
  linarith only [ee,nn]

end FranklS31RowOneNorthMonotonic
#print axioms FranklS31RowOneNorthMonotonic.row1_signed_actual_endpoint
