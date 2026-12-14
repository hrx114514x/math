import Suite.FranklS31ActualTileReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FranklS31SmallRateTail
open Set Real Filter Finset
open scoped Topology
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklS31ActualFeatureSeries (V rateFeature pen actual_penalty_series actual_feature_series)
open FranklS31ActualNorm

theorem V_le_one {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) : V x≤1 := by
  by_cases h1 : x=1
  · subst x
    simp [V]
  have hp : 0<1-x := sub_pos.mpr (hx.2.lt_of_ne h1)
  have H : log ((1-x)⁻¹)≤(1-x)⁻¹-1 :=
    (log_le_sub_one_of_pos (inv_pos.mpr hp))
  rw [log_inv] at H
  have H' := mul_le_mul_of_nonneg_left H hp.le
  have E : (1-x)*((1-x)⁻¹-1)=x := by field_simp [hp.ne'] <;> ring
  rw [E] at H'
  unfold V
  exact (div_le_iff₀ hx.1).mpr (by linarith only [H'])

theorem A0_le_one_sub_log {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) : A0 x≤1-log x := by
  rw [FranklS31ActualFeatureSeries.A0_eq_V hx.1]
  linarith only [V_le_one hx]

theorem A0_nonneg {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) : 0≤A0 x := by
  unfold A0
  rw [bitEntropy_eq_bin]
  exact div_nonneg (binEntropy_nonneg hx.1.le hx.2) hx.1.le

theorem rate_feature_nonneg {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) : 0≤rateFeature x := by
  have pos (j : ℕ) : 0≤d (j+2) := by
    rw [d_eq]
    apply div_nonneg
    · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · positivity
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (actual_feature_series hx)
  exact Eventually.of_forall fun n=>sum_nonneg fun j _=>mul_nonneg (pos j) (pow_nonneg hx.1.le _)

theorem rate_feature_mono {x y : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1)
    (hxy : x≤y) : rateFeature x≤rateFeature y := by
  have pos (j : ℕ) : 0≤d (j+2) := by
    rw [d_eq]
    apply div_nonneg
    · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · positivity
  apply le_of_tendsto_of_tendsto (actual_feature_series hx) (actual_feature_series hy)
  exact Eventually.of_forall fun n=>sum_le_sum fun j _=>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy _) (pos j)

theorem penalty_mono {x y : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1)
    (hxy : x≤y) : pen x≤pen y := by
  apply le_of_tendsto_of_tendsto (actual_penalty_series hx) (actual_penalty_series hy)
  exact Eventually.of_forall fun n=>sum_le_sum fun j _=>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy _) (c_pos (by omega) scale_lower).le

private theorem xlog_deriv {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun t : ℝ=>t*(1-log t)) (-log x) x := by
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_log hx.ne')) using 1
  simp only [id_eq,zero_sub,mul_one,one_mul]
  field_simp [hx.ne']
  ring

theorem x_times_one_sub_log_mono : MonotoneOn (fun t : ℝ=>t*(1-log t)) (Ioc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun x hx=>(xlog_deriv hx.1).continuousAt.continuousWithinAt
  · exact fun x hx=>(xlog_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x h
    have hx := interior_subset h
    rw [(xlog_deriv hx.1).deriv]
    exact neg_nonneg.mpr (log_nonpos hx.1.le hx.2)

/-- At small x the true reciprocal penalty has a uniform lower
bound per unit of entropy gap. No small-rate derivative sign for
the complete two-rate objective is asserted. -/
theorem reciprocal_rate_charge
    {x x₀ y : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) (hx₀ : x₀∈Set.Ioc (0:ℝ) 1)
    (hy : y∈Set.Ioc (0:ℝ) 1) (hxx : x≤x₀) (hgap : 0<A0 x-A0 y) :
    1/(x₀*(1-log x₀)) ≤ 1/(x*(A0 x-A0 y)) := by
  have hm := x_times_one_sub_log_mono hx hx₀ hxx
  have H : A0 x-A0 y≤1-log x := by
    linarith only [A0_le_one_sub_log hx,A0_nonneg hy]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hx.1 hgap)
    ((mul_le_mul_of_nonneg_left H hx.1.le).trans hm)

/-- The active free branch is nonnegative even after the hinge debit.
The shift is the exact 2(t−tminus) identity, divided by m. -/
theorem free_common_nonnegative {m τ tminus δ charge u : ℝ}
    (hm : 0<m) (hτ : 0≤τ) (hδ : 0≤δ) (ht : 0≤tminus) (hu : 0≤u)
    (hplus : 0<m*τ+tminus)
    (hcharge : charge=(m*τ)^2-tminus^2) :
    0≤2*τ*u+min 0 (δ-2*charge/(m*τ+tminus)*u)/m := by
  have E : 2*charge/(m*τ+tminus)=2*(m*τ-tminus) := by
    rw [hcharge]
    field_simp [hplus.ne']
    ring
  rw [E]
  rcases le_total 0 (δ-2*(m*τ-tminus)*u) with H|H
  · rw [min_eq_left H,zero_div,add_zero]
    positivity
  · rw [min_eq_right H]
    have HN : 0≤(δ+2*tminus*u)/m := div_nonneg (add_nonneg hδ (by positivity)) hm.le
    apply HN.trans_eq
    field_simp [hm.ne'] <;> ring

/-- The actual normalized mixed small-rate pair, before multiplying
by m². The constant single-site lower L typically is −2M−P(x₀²).
The entropy gap Δ, feature prices and the outer site term are left literal. -/
theorem small_rate_reciprocal_envelope {x x₀ y e η m L sx sy : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hx₀ : x₀∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1)
    (hxx : x≤x₀) (hgap : 0<A0 x₀-A0 y)
    (hA : A0 x₀≤A0 x) (hΔ : 0≤e-A0 y)
    (hη : 0≤η) (hm : 0≤m)
    (hsite : L+η*m/x≤sx) :
    let w := (e-A0 y)/(A0 x-A0 y)
    sy+(e-A0 y)*(η*m/(x₀*(1-log x₀)) -
       max 0 (sy-L)/(A0 x₀-A0 y)) ≤ w*sx+(1-w)*sy := by
  dsimp only
  let Δ := e-A0 y
  let D := A0 x-A0 y
  let D₀ := A0 x₀-A0 y
  have hD : 0<D := hgap.trans_le (sub_le_sub_right hA _)
  have g := reciprocal_rate_charge hx hx₀ hy hxx hD
  have g' := mul_le_mul_of_nonneg_left g (mul_nonneg hη hm)
  have r : η*m/(x₀*(1-log x₀))≤(η*m/x)/D := by
    calc
      _ = η*m*(1/(x₀*(1-log x₀))) := by ring
      _ ≤ η*m*(1/(x*(A0 x-A0 y))) := g'
      _ = _ := by change η*m*(1/(x*D))=(η*m/x)/D; field_simp [hx.1.ne',hD.ne'] <;> ring
  have cost : (sy-L)/D≤max 0 (sy-L)/D₀ :=
    (div_le_div_of_nonneg_right (le_max_right _ _) hD.le).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) hgap (sub_le_sub_right hA _))
  have hd : η*m/(x₀*(1-log x₀)) - max 0 (sy-L)/D₀ ≤ (sx-sy)/D := by
    calc
      _ ≤ (η*m/x)/D-(sy-L)/D := sub_le_sub r cost
      _ = (L+η*m/x-sy)/D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right hsite _) hD.le
  have hΔ' : 0≤Δ := hΔ
  have T := mul_le_mul_of_nonneg_left hd hΔ'
  change sy+Δ*(η*m/(x₀*(1-log x₀))-max 0 (sy-L)/D₀) ≤ Δ/D*sx+(1-Δ/D)*sy
  calc
    _ ≤ sy+Δ*((sx-sy)/D) := add_le_add_left T _
    _ = _ := by ring

/-- Actual feature image of the small-rate tail: the interval can
use the root endpoint alone, so it makes no logarithm call at x=0. -/
theorem tail_feature_interval {x x₀ y e : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1)
    (hxy : x≤y) (hgap : 0<A0 x₀-A0 y) (hA : A0 x₀≤A0 x)
    (hΔ : 0≤e-A0 y) (hFit : e≤A0 x) :
    let w := (e-A0 y)/(A0 x-A0 y)
    let cap := min 1 ((e-A0 y)/(A0 x₀-A0 y))
    let feature := w*rateFeature x+(1-w)*rateFeature y
    (1-cap)*rateFeature y≤feature ∧ feature≤rateFeature y := by
  dsimp only
  let w := (e-A0 y)/(A0 x-A0 y)
  let cap := min 1 ((e-A0 y)/(A0 x₀-A0 y))
  have hD : 0<A0 x-A0 y := hgap.trans_le (sub_le_sub_right hA _)
  have hw0 : 0≤w := div_nonneg hΔ hD.le
  have hw1 : w≤1 := (div_le_iff₀ hD).mpr (by linarith only [hFit])
  have hwc : w≤cap := le_min hw1
    (div_le_div_of_nonneg_left hΔ hgap (sub_le_sub_right hA _))
  have pY := rate_feature_nonneg hy
  have pX := rate_feature_nonneg hx
  have fxy := rate_feature_mono hx hy hxy
  constructor
  · have H := mul_le_mul_of_nonneg_right (sub_le_sub_left hwc 1) pY
    change (1-cap)*rateFeature y≤w*rateFeature x+(1-w)*rateFeature y
    linarith only [H,mul_nonneg hw0 pX]
  · have H := mul_le_mul_of_nonneg_left fxy hw0
    change w*rateFeature x+(1-w)*rateFeature y≤rateFeature y
    calc
      _ ≤ w*rateFeature y+(1-w)*rateFeature y := add_le_add_right H _
      _ = _ := by ring


end FranklS31SmallRateTail

#print axioms FranklS31SmallRateTail.reciprocal_rate_charge
#print axioms FranklS31SmallRateTail.free_common_nonnegative

#print axioms FranklS31SmallRateTail.small_rate_reciprocal_envelope
#print axioms FranklS31SmallRateTail.tail_feature_interval
