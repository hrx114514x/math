import Suite.FranklS31SmallRateTail
import Suite.FranklS31FittedBandBranch

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31FeatureGram FranklS31SmallRateTail
open FranklV22YZEarlyTangent (A0 A0_derivative)
noncomputable section

theorem A0_anti_Ioc : StrictAntiOn A0 (Ioc (0:ℝ) 1) := by
  have H : StrictAntiOn A0 (Ioo (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun a ha=>(A0_derivative a ha).continuousAt.continuousWithinAt
    · intro a ha
      have ha' := interior_subset ha
      rw [(A0_derivative a ha').deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos ha'.1 _)
      exact log_neg (sub_pos.mpr ha'.2) (by linarith only [ha'.1])
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hy.2 with hlt|h1
  · exact H ⟨hx.1,hxy.trans hlt⟩ ⟨hy.1,hlt⟩ hxy
  · subst y
    unfold A0
    rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,
      FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,binEntropy_one,zero_div]
    exact div_pos (binEntropy_pos hx.1 hxy) hx.1

theorem reciprocal_poly_interval_floor {N ξ fc lo hi f : ℝ} (hN : 0<N)
    (hL : lo≤f) (hH : f≤hi) :
    let v := fc-ξ*N/2
    let d := max 0 (max (lo-v) (v-hi))
    d^2/N-ξ^2*N/4≤reciprocalPoly N ξ (f-fc) := by
  intro v d
  have h0 : 0≤d := le_max_left _ _
  have hd : d≤|f-v| := max_le (abs_nonneg _)
    (max_le ((sub_le_sub_right hL _).trans (le_abs_self _))
      ((sub_le_sub_left hH _).trans (by rw [←neg_sub]; exact neg_le_abs _)))
  have hs := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hd 2) hN.le
  rw [sq_abs] at hs
  have ee : (f-v)^2/N-ξ^2*N/4 = reciprocalPoly N ξ (f-fc) := by
    unfold reciprocalPoly v
    field_simp [hN.ne'] <;> ring
  linarith

theorem high_common_nonneg_small {x m τ k d : ℝ} (hx : 0<x) (hm : 0<m)
    (hvol : k*x^2≤(m*τ)^2) (hd : 0≤d) :
    0≤x*(d-k)/m+m*τ^2/x := by
  apply nonneg_of_mul_nonneg_left _ (show 0<m*x by positivity)
  have he : (x*(d-k)/m+m*τ^2/x)*(m*x) = x^2*d + ((m*τ)^2-k*x^2) := by
    field_simp [hx.ne',hm.ne'] <;> ring
  rw [he]
  exact add_nonneg (mul_nonneg (sq_nonneg _) hd) (sub_nonneg.mpr hvol)

theorem common_branches_match_on_interface {m τ δ t y d : ℝ}
    (hm : 0<m) (hτ : 0<τ) (hδ : 0≤δ) (ht : 0≤t)
    (hy : (0.18:ℝ)≤y) (hd : d*y^2=(m*τ)^2) :
    2*τ*sqrt d+min 0 (δ-2*(0.09*δ)/(m*τ+t)*sqrt d)/m =
      y*d/m+m*τ^2/y := by
  have H : 0<y := by linarith
  have v : 0<m*τ := mul_pos hm hτ
  have hp : 0<m*τ+t := by linarith
  have hdiv : d=(m*τ/y)^2 := by
    have hb : d=(m*τ)^2/y^2 := (eq_div_iff (pow_ne_zero _ H.ne')).2 hd
    simpa only [div_pow] using hb
  have hs : sqrt d=m*τ/y := by rw [hdiv,sqrt_sq (div_nonneg v.le H.le)]
  have hC : 2*(0.09*δ)/(m*τ+t)*sqrt d≤δ := by
    rw [hs,div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos hp H)).2
    have h₁ : (0.18:ℝ)*(m*τ)≤y*(m*τ) := mul_le_mul_of_nonneg_right hy v.le
    have h₂ : y*(m*τ)≤(m*τ+t)*y := by
      rw [add_mul,mul_comm y (m*τ)]
      exact le_add_of_nonneg_right (mul_nonneg ht H.le)
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hδ
    nlinarith only [h₃]
  rw [min_eq_left (sub_nonneg.mpr hC),zero_div,add_zero,hs,hdiv]
  field_simp [H.ne',hm.ne'] <;> ring

end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.reciprocal_poly_interval_floor
#print axioms FranklS31ActualSmallTail.common_branches_match_on_interface
