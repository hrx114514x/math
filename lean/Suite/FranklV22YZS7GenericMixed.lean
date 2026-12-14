import Suite.FranklV22YZS7BaselineAll
import Suite.FranklV22YZS7MixedTailLedger
namespace FranklV22YZS7GenericMixed
open Real Set Finset FranklV22YZS7Ledger FranklV22YZS7NormalizedCells
open FranklV22YZS7Ray80 (t om)
open FranklV22YZS7BaselineAll FranklV22YZS7Tails
open FranklV22YZS7MixedTailLedger FranklV22YZAdaptiveSecondTier
open FranklV22YZE2SimpleDebit FranklV22YZBreakpoints
open FranklV22ShiftEntropyConcave FranklV22ShiftRatLog
def priceL (p : PlaneTile) := (tileSupport p).1
def priceH (p : PlaneTile) := (tileSupport p).2
def mL (p : PlaneTile) := p.cl-p.margin/4
def mH (p : PlaneTile) := max 0 p.ch-p.margin/4
def lowPriceSimple (p : PlaneTile) : Bool :=
  let F := priceL p*2.44+p.lam*2.99+mL p
  decide (0≤priceL p ∧ 0≤p.lam ∧ 0≤F ∧ 1≤om*F^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_all_simple_low_prices :
    (officialMixed.all (fun v=>v.2.all lowPriceSimple))=true := by native_decide
private theorem log20_299 : (2.99:ℝ)≤log 20 := by
  have H := (directed_log 20 (by norm_num) (by native_decide)).1
  have L : ((2.99:ℚ):ℝ)≤(lower 20:ℝ) :=
    Rat.cast_le.mpr (by native_decide : (2.99:ℚ)≤lower 20)
  norm_num at L H ⊢
  exact L.trans H
theorem actual_mixed_low_rate (j : ℕ) (p : PlaneTile) (hc : lowerTile j p=true)
    (ht : lowPriceSimple p=true) (x : ℝ) (hx : x∈Icc (0:ℝ) 0.993) :
    score j x≤sqrt (om:ℝ)*((priceL p:ℝ)*g x+(p.lam:ℝ)*h x+(mL p:ℝ)*x) := by
  by_cases H : 0.05≤x
  · have N := rational_dirs_unit ((j:ℚ)/80)
    have J := intervalCheck_sound _ _
      (fun l r h z hz=>normalizedCell_sound _ _ _ _ _ l r h N z hz)
      28 0.05 0.993 hc x (by push_cast; exact ⟨H,hx.2⟩)
    exact J
  · obtain ⟨a0,l0,b0,b2⟩ := of_decide_eq_true ht
    let F : ℚ := priceL p*2.44+p.lam*2.99+mL p
    have O : 0<sqrt (om:ℝ) := sqrt_pos.2 (by norm_num [om])
    have A : (2.44:ℝ)≤sqrt (2*(2.99:ℝ)) := le_sqrt_of_sq_le (by norm_num)
    have B : (1:ℝ)≤(om:ℝ)*(F:ℝ)^2 := by
      have Q : (1:ℚ)≤om*F^2 := b2
      have W := (Rat.cast_le (K:=ℝ)).mpr Q
      push_cast at W
      exact W
    have F0 : 0≤(F:ℝ) := Rat.cast_nonneg.mpr b0
    have J : 1/sqrt (om:ℝ)≤(F:ℝ) := by
      apply (div_le_iff₀ O).2
      have V : ((F:ℝ)*sqrt (om:ℝ))^2=(om:ℝ)*(F:ℝ)^2 := by
        rw [mul_pow,sq_sqrt (by norm_num [om])]
        ring
      apply le_of_sq_le_sq _ (mul_nonneg F0 (sqrt_nonneg _))
      rwa [V,one_pow]
    have E : (F:ℝ)≤(priceL p:ℝ)*sqrt (2*(2.99:ℝ))+(p.lam:ℝ)*2.99+(mL p:ℝ) := by
      unfold F
      push_cast
      norm_num at A ⊢
      linarith only [mul_le_mul_of_nonneg_left A (Rat.cast_nonneg.mpr a0)]
    have Y : score j x≤f x := proj_le_f x _ _ ⟨hx.1,hx.2.trans (by norm_num)⟩
      (rational_dirs_unit ((j:ℚ)/80))
    exact Y.trans (actual_low_end_f 2.99 _ _ _ log20_299 (by norm_num)
      (Rat.cast_nonneg.mpr a0) (Rat.cast_nonneg.mpr l0) (J.trans E) x ⟨hx.1,le_of_not_ge H⟩)

theorem actual_mixed_high_rate (j : ℕ) (p : PlaneTile) (hc : upperTile j p=true)
    (htL : lowPriceSimple p=true) (ht : upperPriceCheck p=true)
    (x : ℝ) (hx : x∈Icc (0.993:ℝ) 1) :
    score j x≤sqrt (om:ℝ)*((priceH p:ℝ)*g x+(p.lam:ℝ)*h x+(mH p:ℝ)*x) := by
  by_cases H : x≤0.9999999
  · have N := rational_dirs_unit ((j:ℚ)/80)
    have J := intervalCheck_sound _ _
      (fun l r h z hz => normalizedCell_sound _ _ _ _ _ l r h N z hz)
      28 0.993 0.9999999 hc x (by push_cast; exact ⟨hx.1,H⟩)
    exact J
  · obtain ⟨L,U⟩ := of_decide_eq_true ht
    obtain ⟨_,l0,_,_⟩ := of_decide_eq_true htL
    have hx0 : 0≤x := by linarith only [hx.1]
    have E : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg hx0 hx.2
    have W := proj_le_f x _ _ ⟨hx0,hx.2⟩ (rational_dirs_unit ((j:ℚ)/80))
    apply W.trans
    apply (actual_far_upper_f x ⟨le_of_not_ge H,hx.2⟩).trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have BB' : ((0.47:ℚ):ℝ)≤(priceH p:ℝ) := Rat.cast_le.mpr L
    have BB : (0.47:ℝ)≤(priceH p:ℝ) := by norm_num at BB' ⊢; exact BB'
    have L' : 0≤(p.lam:ℝ) := Rat.cast_nonneg.mpr l0
    have U' : 0≤(mH p:ℝ) := Rat.cast_nonneg.mpr U
    linarith only [mul_le_mul_of_nonneg_right BB (show 0≤g x from sqrt_nonneg _),
      mul_nonneg L' E,mul_nonneg U' hx0]
#print axioms actual_mixed_low_rate
#print axioms actual_mixed_high_rate
end FranklV22YZS7GenericMixed
