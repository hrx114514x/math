import Suite.FranklV22YZS7ProjectedCells
import Suite.FranklV22YZS7Tails
import Suite.FranklV22YZS7MixedThree
namespace FranklV22YZS7MixedThreePoint
open Real Set FranklV22YZS7Projection FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22ShiftEntropyConcave FranklV22ShiftRatLog FranklV22YZS7Ray80
open FranklV22YZS7Tails FranklV22YZS7Ledger FranklV22YZAdaptiveSecondTier FranklV22YZE2SimpleDebit
open FranklV22YZClosedRateCell

def sourcePair := officialMixed[3]!
def tile : PlaneTile := (sourcePair.2[9]?).getD ⟨0,0,0,0,0,0,[]⟩
noncomputable def score (x : ℝ) := ((rdir1 ((3:ℚ)/80):ℚ):ℝ)*anchorProjection x (t:ℝ)+
  ((rdir2 ((3:ℚ)/80):ℚ):ℝ)*orthogonalResidual x (t:ℝ)
def A : ℚ := (tileSupport tile).1
def B : ℚ := (tileSupport tile).2
def L : ℚ := tile.lam
def cL : ℚ := tile.cl-tile.margin/4
def cH : ℚ := max 0 tile.ch-tile.margin/4
def LL : ℚ := lower 20
def gateLogSqrtLo : ℚ := sqrtL (2*LL)
def BL : ℚ := A*gateLogSqrtLo+L*LL+cL

private theorem prices : 0≤A ∧ (0.47:ℚ)≤B ∧ 0≤L ∧ 0≤cH ∧
    0≤LL ∧ 0≤gateLogSqrtLo ∧ gateLogSqrtLo^2≤2*LL ∧ 0≤BL ∧ 1≤om*BL^2 := by native_decide

private theorem anchor_le_f (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    score x≤f x := by
  have T : (t:ℝ)∈Icc (0:ℝ) 1 := by norm_num [t]
  have Q := residual_quadratic x x (t:ℝ) hx hx T anchor_pos 1 0
  have R : 0≤D x x-(anchorProjection x (t:ℝ))^2 := by
    rw [anchorProjection,div_pow,sq_sqrt anchor_pos.le]
    simpa using Q
  rw [f_eq]
  have N : ((rdir1 ((3:ℚ)/80):ℚ):ℝ)^2+((rdir2 ((3:ℚ)/80):ℚ):ℝ)^2=1 := by
    norm_num [rdir1,rdir2]
  unfold score
  apply le_sqrt_of_sq_le
  have W := sq_nonneg (((rdir2 ((3:ℚ)/80):ℚ):ℝ)*anchorProjection x (t:ℝ)-
    ((rdir1 ((3:ℚ)/80):ℚ):ℝ)*orthogonalResidual x (t:ℝ))
  have P : (anchorProjection x (t:ℝ))^2+(orthogonalResidual x (t:ℝ))^2=D x x := by
    unfold orthogonalResidual
    rw [sq_sqrt R]
    ring
  linear_combination W+((anchorProjection x (t:ℝ))^2+(orthogonalResidual x (t:ℝ))^2)*N+P

theorem actual_mixed_three_nine_low (x : ℝ) (hx : x∈Icc (0:ℝ) 0.993) :
    score x ≤ sqrt (om:ℝ)*((A:ℝ)*g x+(L:ℝ)*h x+(cL:ℝ)*x) := by
  by_cases H : 0.05≤x
  · have V : mixedLowCheck 3 tile=true := by
      have Q := genuine_mixed_three_nine.1
      change mixedLowCheck sourcePair.1 tile=true at Q
      exact Q
    have N : ((rdir1 ((3:ℚ)/80):ℚ):ℝ)^2+((rdir2 ((3:ℚ)/80):ℚ):ℝ)^2=1 := by
      norm_num [rdir1,rdir2]
    have J := intervalCheck_sound _ _ (fun l r h z hz => projectedCell_sound _ _ _ _ _ l r h N z hz)
      28 0.05 0.993 V x (by push_cast; exact ⟨H,hx.2⟩)
    simpa [score,A,L,cL] using J
  · have O : 0<sqrt (om:ℝ) := sqrt_pos.2 (by norm_num [om])
    have G : (gateLogSqrtLo:ℝ)≤sqrt (2*(LL:ℝ)) := le_sqrt_of_sq_le (by exact_mod_cast prices.2.2.2.2.2.2.1)
    have F : (1:ℝ)≤(om:ℝ)*(BL:ℝ)^2 := by exact_mod_cast prices.2.2.2.2.2.2.2.2
    have F0 : 0≤(BL:ℝ) := Rat.cast_nonneg.mpr prices.2.2.2.2.2.2.2.1
    have J : 1/sqrt (om:ℝ)≤(BL:ℝ) := by
      apply (div_le_iff₀ O).2
      have V : ((BL:ℝ)*sqrt (om:ℝ))^2=(om:ℝ)*(BL:ℝ)^2 := by
        rw [mul_pow,sq_sqrt (by norm_num [om])]
        ring
      by_contra! K
      nlinarith only [F,V,mul_pos (sub_pos.2 K) (show 0<(1:ℝ)+(BL:ℝ)*sqrt (om:ℝ) by positivity)]
    have AH := mul_le_mul_of_nonneg_left G (Rat.cast_nonneg.mpr prices.1)
    have K : (BL:ℝ)≤(A:ℝ)*sqrt (2*(LL:ℝ))+(L:ℝ)*(LL:ℝ)+(cL:ℝ) := by
      unfold BL
      push_cast
      linarith only [AH]
    exact (anchor_le_f x ⟨hx.1,hx.2.trans (by norm_num)⟩).trans
      (actual_low_end_f _ _ _ _ ((directed_log 20 (by norm_num) (by decide +kernel)).1)
        (Rat.cast_nonneg.mpr prices.2.2.2.2.1) (Rat.cast_nonneg.mpr prices.1)
        (Rat.cast_nonneg.mpr prices.2.2.1) (J.trans K) x ⟨hx.1,le_of_not_ge H⟩)

theorem actual_mixed_three_nine_high (x : ℝ) (hx : x∈Icc (0.993:ℝ) 1) :
    score x ≤ sqrt (om:ℝ)*((B:ℝ)*g x+(L:ℝ)*h x+(cH:ℝ)*x) := by
  by_cases H : x≤0.9999999
  · have V : mixedHighCheck 3 tile=true := by
      have Q := genuine_mixed_three_nine.2
      change mixedHighCheck sourcePair.1 tile=true at Q
      exact Q
    have N : ((rdir1 ((3:ℚ)/80):ℚ):ℝ)^2+((rdir2 ((3:ℚ)/80):ℚ):ℝ)^2=1 := by
      norm_num [rdir1,rdir2]
    have J := intervalCheck_sound _ _ (fun l r h z hz => projectedCell_sound _ _ _ _ _ l r h N z hz)
      28 0.993 0.9999999 V x (by push_cast; exact ⟨hx.1,H⟩)
    simpa [score,B,L,cH] using J
  · have hx0 : 0≤x := by linarith only [hx.1]
    have E : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg hx0 hx.2
    apply (anchor_le_f x ⟨hx0,hx.2⟩).trans
    apply (actual_far_upper_f x ⟨le_of_not_ge H,hx.2⟩).trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have BB : (0.47:ℝ)≤(B:ℝ) := by
      have BB' : ((0.47:ℚ):ℝ)≤(B:ℝ) := Rat.cast_le.mpr prices.2.1
      norm_num at BB' ⊢
      exact BB'
    linarith only [mul_le_mul_of_nonneg_right BB (show 0≤g x from sqrt_nonneg _),
      mul_nonneg (Rat.cast_nonneg.mpr prices.2.2.1) E,
      mul_nonneg (Rat.cast_nonneg.mpr prices.2.2.2.1) hx0]
#print axioms actual_mixed_three_nine_low
#print axioms actual_mixed_three_nine_high
end FranklV22YZS7MixedThreePoint
