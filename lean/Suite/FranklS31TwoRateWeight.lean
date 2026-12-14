import Suite.FranklS31ActualTileReduction

namespace FranklS31TwoRateWeight
open scoped Topology
open Set Finset Real Filter
open FranklS31ActualFeatureSeries
open FranklS31ActualTileReduction (gram)
open FranklS31ActualNorm
open FranklS31FeatureGram

/-- Exact two-rate Gram dominates the reciprocal feature direction.
This is the quantitative Schur complement used for fitted q endpoints. -/
theorem gram_pays_actual_feature_difference {x y : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1) :
    (rateFeature x-rateFeature y)^2/s31HighN≤gram x y := by
  have pos (j : ℕ) : 0<c (j+2) := c_pos (by omega) scale_lower
  let u (j : ℕ) := d (j+2)/c (j+2)
  let Δ (j : ℕ) := x^(j+1)-y^(j+1)
  have p (j : ℕ) : c (j+2)*u j=d (j+2) := by
    dsimp [u]
    field_simp [(pos j).ne']
  have p₂ (j : ℕ) : c (j+2)*(u j)^2=(d (j+2))^2/c (j+2) := by
    dsimp [u]
    field_simp [(pos j).ne'] <;> ring
  have hn (n : ℕ) : ∑ j∈range n,c (j+2)*(u j)^2≤s31HighN := by
    simp only [p₂]
    exact actual_s31_uniform_norm n
  have pay (n : ℕ) := negative_moment_gram_pays_reciprocal (range n) (fun j=>c (j+2)) u Δ
    s31HighN (fun i _=>(pos i).le) (by norm_num [s31HighN]) (hn n)
  have lim1 : Tendsto (fun n=>∑ j∈range n,c (j+2)*u j*Δ j) atTop
      (𝓝 (rateFeature x-rateFeature y)) := by
    convert (actual_feature_series hx).sub (actual_feature_series hy) using 1
    ext n
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [p,show Δ j=x^(j+1)-y^(j+1) by rfl,mul_sub]
  have hXX : x*x∈Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos hx.1 hx.1,(mul_le_of_le_one_right hx.1.le hx.2).trans hx.2⟩
  have hXY : x*y∈Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_right hx.1.le hy.2).trans hx.2⟩
  have hYY : y*y∈Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos hy.1 hy.1,(mul_le_of_le_one_right hy.1.le hy.2).trans hy.2⟩
  have lim2 : Tendsto (fun n=>∑ j∈range n,c (j+2)*(Δ j)^2) atTop (𝓝 (gram x y)) := by
    unfold gram
    convert ((actual_penalty_series hXX).add (actual_penalty_series hYY)).sub
      ((actual_penalty_series hXY).const_mul 2) using 1
    ext n
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [Δ]
    simp only [mul_pow]
    ring
  exact le_of_tendsto_of_tendsto ((lim1.pow 2).div_const _) lim2 (Eventually.of_forall pay)

/-- The two-rate scalar at fixed x,y is concave in its entropy-induced
weight. This includes any affine part from the entropy multiplier. -/
theorem two_rate_endpoint_floor {x y A B fc ξ w₀ w₁ w t L : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1)
    (ht : t∈Set.Icc (0:ℝ) 1) (hw : w=t*w₀+(1-t)*w₁) :
    let F := fun s => A+B*s+s*(1-s)*gram x y+
      reciprocalPoly s31HighN ξ (s*rateFeature x+(1-s)*rateFeature y-fc)
    L≤F w₀ → L≤F w₁ → L≤F w := by
  dsimp only
  intro h₀ h₁
  let X := rateFeature x
  let Y := rateFeature y
  let G := gram x y
  let F := fun s => A+B*s+s*(1-s)*G+reciprocalPoly s31HighN ξ (s*X+(1-s)*Y-fc)
  have H : 0≤G-(X-Y)^2/s31HighN := sub_nonneg.mpr (gram_pays_actual_feature_difference hx hy)
  have identity : F w-(t*F w₀+(1-t)*F w₁)=
      t*(1-t)*(w₀-w₁)^2*(G-(X-Y)^2/s31HighN) := by
    rw [hw]
    unfold F reciprocalPoly
    ring
  have K := mul_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (w₀-w₁))) H
  have W : L≤t*F w₀+(1-t)*F w₁ := by
    have k := add_le_add (mul_le_mul_of_nonneg_left h₀ ht.1)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    rw [←add_mul,show t+(1-t)=1 by ring,one_mul] at k
    exact k
  change L≤F w
  rw [←identity] at K
  exact W.trans (sub_nonneg.mp K)

end FranklS31TwoRateWeight
#print axioms FranklS31TwoRateWeight.gram_pays_actual_feature_difference
#print axioms FranklS31TwoRateWeight.two_rate_endpoint_floor
