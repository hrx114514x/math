import Suite.FranklS31RowFourSeam

namespace FranklS31RowFourSeamCorrection
open Real Set
open FranklS31RowFourSeam FranklS31CenteredDerivative FranklS31ActualSmallTail
open FranklS31RowFourMixedCenteredEval (realSite)
open FranklS31TightRowOne (energy)
noncomputable section
set_option maxHeartbeats 2000000

def gap (x : ℝ) : ℝ := x * sqrt (siteD k4 x) - m4*t4

def correction (x : ℝ) : ℝ := (min 0 (gap x))^2/(m4*x)

def hinge (x : ℝ) : ℝ := min 0 (extraGain k4 δ4 shift4 x)/m4

theorem m_pos : 0<m4 := by
  change 0<((0.6112:ℚ):ℝ)
  norm_num

theorem t_pos : 0<t4 := by
  change 0<((0.6865612:ℚ):ℝ)
  norm_num

theorem e_nonneg : 0≤constR energy := by
  change 0≤((2.12392:ℚ):ℝ)
  norm_num

theorem branch_nonneg_iff {x : ℝ} (hx : 0<x) (hd : 0≤siteD k4 x) :
    0≤branchR (3:Fin 7) x ↔ 0≤gap x := by
  rw [row_four_branch_as_square x hx]
  have hp : 0<x*sqrt (siteD k4 x)+m4*t4 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hx.le (sqrt_nonneg _)) (mul_pos m_pos t_pos)
  have E : x^2*siteD k4 x-(m4*t4)^2 =
      gap x*(x*sqrt (siteD k4 x)+m4*t4) := by
    unfold gap
    nth_rw 1 [←Real.sq_sqrt hd]
    ring
  rw [E]
  exact mul_nonneg_iff_of_pos_right hp

theorem site_eq_corrected_with_rebate {x : ℝ} (hx : 0<x) (hd : 0≤siteD k4 x) :
    actualSite (3:Fin 7) x =
      realSite true x + constR energy *
        (correction x + if gap x < 0 then -hinge x else 0) := by
  have hb := branch_nonneg_iff hx hd
  by_cases H : 0≤gap x
  · rw [actualSite,if_pos (hb.mpr H),row_four_siteR_is_realSite]
    simp [correction,min_eq_left H,not_lt_of_ge H]
  · have H' := lt_of_not_ge H
    rw [actualSite,if_neg (fun J => H (hb.mp J)),row_four_siteR_is_realSite,
      if_pos H']
    have E := constrained_sub_free_square hx.ne' m_pos.ne' hd (k:=k4) (τ:=t4)
    have EC : commonConstrained k4 t4 m4 x-commonFree k4 t4 x=correction x := by
      rw [correction,min_eq_right H'.le]
      exact E
    unfold realSite
    simp only [if_true,if_false,Bool.false_eq_true]
    change _ + constR energy*commonConstrained k4 t4 m4 x+_ =
      _ + constR energy*commonFreeHinge k4 t4 m4 δ4 shift4 x+_ +
      constR energy*(correction x + -hinge x)
    have E' : commonFreeHinge k4 t4 m4 δ4 shift4 x =
        commonFree k4 t4 x + hinge x := rfl
    rw [E',←EC]
    ring

theorem corrected_site_le_actual {x : ℝ} (hx : 0<x) (hd : 0≤siteD k4 x) :
    realSite true x + constR energy*correction x≤actualSite (3:Fin 7) x := by
  rw [site_eq_corrected_with_rebate hx hd]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ e_nonneg
  apply le_add_of_nonneg_right
  split_ifs
  · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) m_pos.le)
  · exact le_rfl

theorem corrected_site_eq_actual_of_inactive {x : ℝ} (hx : 0<x) (hd : 0≤siteD k4 x)
    (hg : 0≤extraGain k4 δ4 shift4 x) :
    realSite true x + constR energy*correction x=actualSite (3:Fin 7) x := by
  rw [site_eq_corrected_with_rebate hx hd]
  simp [hinge,min_eq_left hg]

theorem correction_le_of_gap_lower {x ε : ℝ} (hx : 0<x) (he : 0≤ε)
    (h : -ε≤gap x) : correction x≤ε^2/(m4*x) := by
  unfold correction
  apply div_le_div_of_nonneg_right _ (mul_nonneg m_pos.le hx.le)
  have hl : -ε≤min 0 (gap x) := le_min (neg_nonpos.mpr he) h
  have hu : min 0 (gap x)≤0 := min_le_left _ _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hu.trans he))]

theorem correction_ge_of_gap_upper {x ε : ℝ} (hx : 0<x) (he : 0≤ε)
    (h : gap x≤ -ε) : ε^2/(m4*x)≤correction x := by
  unfold correction
  apply div_le_div_of_nonneg_right _ (mul_nonneg m_pos.le hx.le)
  have hu : min 0 (gap x)≤ -ε := (min_le_right _ _).trans h
  have H := mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (hu.trans (neg_le_self he)))
  nlinarith only [H]

theorem corrected_pair_le_actual (q : ℚ) (x y : ℝ)
    (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1) (hq : (q:ℝ)∈Ioc (0:ℝ) 1)
    (hxy : x<y) (hqy : (q:ℝ)≤y)
    (hD : 0≤siteD k4 x) (hY : branchR (3:Fin 7) y<0) :
    FranklS31RowFourMixedCentered.realScore q x y +
      constR FranklS31TightRowOne.z * FranklS31TwoRateWeight.twoRateWeight q x y *
         (constR energy * correction x) ≤ actualPair (3:Fin 7) q x y := by
  let w := FranklS31TwoRateWeight.twoRateWeight q x y
  have w0 : 0≤w := div_nonneg
    (sub_nonneg.mpr (A0_anti_Ioc.antitoneOn hq hy hqy))
    (sub_nonneg.mpr ((A0_anti_Ioc hx hy hxy).le))
  have hZ : 0≤constR FranklS31TightRowOne.z := by
    change 0≤FranklS31TightRowOne.z.real (FranklS31TailNumerics.tailEnv 0)
    rw [FranklS31InsideFittedBand.mass_eval]
    norm_num
  have hX := corrected_site_le_actual hx.1 hD
  have HY : actualSite (3:Fin 7) y=realSite false y := by
    rw [actualSite,if_neg (not_le.mpr hY),row_four_siteR_is_realSite]
  unfold FranklS31RowFourMixedCentered.realScore FranklS31RowFourMixedCentered.realFixed
  unfold pairScore actualPair FranklS31TwoRateWeight.rowPair
  simp only [HY]
  have wE : weight (FranklV22YZEarlyTangent.A0 q) x y=w := rfl
  rw [wE]
  have N : FranklS31FeatureGram.s31HighN=(0.015095317:ℝ) := by norm_num [FranklS31FeatureGram.s31HighN]
  have EZ : FranklS31TightRowOne.z.real FranklS31RowFourMixedCentered.rhoZero =
      constR FranklS31TightRowOne.z := rfl
  rw [N,EZ]
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX w0) hZ
  change _ + constR FranklS31TightRowOne.z * w * _ ≤ _
  linear_combination H


end
end FranklS31RowFourSeamCorrection
#print axioms FranklS31RowFourSeamCorrection.site_eq_corrected_with_rebate
#print axioms FranklS31RowFourSeamCorrection.corrected_site_le_actual
#print axioms FranklS31RowFourSeamCorrection.corrected_site_eq_actual_of_inactive
#print axioms FranklS31RowFourSeamCorrection.correction_le_of_gap_lower

#print axioms FranklS31RowFourSeamCorrection.correction_ge_of_gap_upper
#print axioms FranklS31RowFourSeamCorrection.corrected_pair_le_actual
