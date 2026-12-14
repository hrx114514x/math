import Suite.FranklV22YZS7Projection
import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22ShiftLateScalar
import Suite.FranklV22YZS7Smooth
import Suite.FranklV22YZBreakpoints
namespace FranklV22YZS7Monotone
open Real Set Filter Topology Finset FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22ShiftEntropyConcave FranklV22ShiftEntropySeries FranklV22YZS7Projection
open scoped BigOperators
theorem hRate_antitone (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    h y/y≤h x/x := by
  have Y := hx.trans_le hxy
  let a := x/y
  have A : 0≤a := by dsimp [a]; positivity
  have AP : a≤1 := (div_le_one Y).2 hxy
  have H := strictConcave_binEntropy.concaveOn.2 (show y∈Icc (0:ℝ) 1 from ⟨Y.le,hy⟩)
    (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num) A (sub_nonneg.2 AP) (show a+(1-a)=1 by ring)
  have AX : a*y=x := div_mul_cancel₀ _ Y.ne'
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero,AX] at H
  simp_rw [←FranklV22ShiftLateScalar.h_eq_bin] at H
  apply (le_div_iff₀ hx).2
  convert H using 1 <;> dsimp [a] <;> ring
theorem gRate_antitone (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    g y/y≤g x/x := by
  have Y := hx.trans_le hxy
  have P (z : ℝ) (hz : 0≤z) : g z/z=sqrt (h (z^2)/z^2) := by
    unfold g
    rw [sqrt_div' _ (sq_nonneg z),sqrt_sq hz]
  rw [P y Y.le,P x hx.le]
  exact sqrt_le_sqrt (hRate_antitone _ _ (sq_pos_of_pos hx)
    (pow_le_pow_left₀ hx.le hxy _) (by nlinarith [mul_nonneg Y.le (sub_nonneg.2 hy)]))
theorem DRate_antitone (x y t : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) (ht : 0<t) (ht' : t≤1) :
    D y t/(y*t)≤D x t/(x*t) := by
  have Hₐ := hx.trans_le hxy
  have L (z : ℝ) (Z : 0<z) (Z₁ : z≤1) :
      Tendsto (F z t) atTop (𝓝 (D z t/(z*t))) := by
    convert (gram_limit Z Z₁ ht ht') using 1
    unfold D
    field_simp [Z.ne',ht.ne']
    ring
  apply le_of_tendsto_of_tendsto (L y Hₐ hy) (L x hx (hxy.trans hy))
  apply Eventually.of_forall
  intro N
  unfold F
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 (pow_le_one₀ ht.le ht'))
  apply mul_le_mul_of_nonneg_left _ (coef_nonneg _)
  exact sub_le_sub_left (pow_le_pow_left₀ hx.le hxy _) _
theorem pRate_antitone (x y t : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) (ht : 0<t) (ht' : t≤1)
    (hT : 0<D t t) :
    anchorProjection y t/y≤anchorProjection x t/x := by
  have Hₐ := hx.trans_le hxy
  have V := mul_le_mul_of_nonneg_left (DRate_antitone x y t hx hxy hy ht ht')
    (show 0≤t/sqrt (D t t) by positivity)
  unfold anchorProjection
  convert V using 1 <;> field_simp [hx.ne',Hₐ.ne',ht.ne',(sqrt_pos.2 hT).ne'] <;> ring
#print axioms hRate_antitone
#print axioms gRate_antitone
#print axioms pRate_antitone
end FranklV22YZS7Monotone
-- Append to the monotone module after adding the verified S7Smooth import.
namespace FranklV22YZS7Monotone
open Real Set FranklV22YZExteriorGram FranklV22YZS7Smooth
theorem residual_midpoint_bound (l r x t : ℝ) (hl : 0<l) (hr : r<1)
    (hx : x∈Icc l r) (ht : t∈Icc (0:ℝ) 1) (hT : 0<D t t) :
    residualRate x t ≤ residualRate ((l+r)/2) t+(r-l)/(2*sqrt (1-r^2)) := by
  let m := (l+r)/2
  have L : 0<r := hl.trans_le (hx.1.trans hx.2)
  have M : 0<m := by dsimp [m]; linarith
  have M' : m≤r := by dsimp [m]; linarith [hx.1,hx.2]
  have X : 0<x := hl.trans_le hx.1
  have X' : x<1 := hx.2.trans_lt hr
  have J : 0<1-r^2 := by
    nlinarith only [mul_pos (sub_pos.2 hr) (show 0<1+r by linarith)]
  have B : 0≤r-l := sub_nonneg.2 (hx.1.trans hx.2)
  have L0 : 0<sqrt (1-r^2) := sqrt_pos.2 J
  have Q : (residualRate x t-residualRate m t)^2≤((r-l)/2)^2/(1-r^2) := by
    by_cases H : m≤x
    · have C := residual_rate_lipschitz m x t M H X' ht hT
      rw [show (residualRate m t-residualRate x t)^2=(residualRate x t-residualRate m t)^2 by ring] at C
      have N : (x-m)^2≤((r-l)/2)^2 :=
        pow_le_pow_left₀ (sub_nonneg.2 H) (by dsimp [m]; linarith [hx.2]) 2
      have D : 1-r^2≤1-x^2 := by nlinarith only [pow_le_pow_left₀ X.le hx.2 2]
      exact C.trans ((div_le_div_of_nonneg_right N (J.le.trans D)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) J D))
    · have C := residual_rate_lipschitz x m t X (le_of_not_ge H) (M'.trans_lt hr) ht hT
      have N : (m-x)^2≤((r-l)/2)^2 :=
        pow_le_pow_left₀ (sub_nonneg.2 (le_of_not_ge H)) (by dsimp [m]; linarith [hx.1]) 2
      have D : 1-r^2≤1-m^2 := by nlinarith only [pow_le_pow_left₀ M.le M' 2]
      exact C.trans ((div_le_div_of_nonneg_right N (J.le.trans D)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) J D))
  have U : (0:ℝ)≤(r-l)/(2*sqrt (1-r^2)) := by positivity
  have V : ((r-l)/(2*sqrt (1-r^2)))^2=((r-l)/2)^2/(1-r^2) := by
    rw [show (r-l)/(2*sqrt (1-r^2))=((r-l)/2)/sqrt (1-r^2) by ring, div_pow,sq_sqrt J.le]
  have H : residualRate x t-residualRate m t≤(r-l)/(2*sqrt (1-r^2)) := by
    by_contra! C
    nlinarith only [Q,V,mul_pos (sub_pos.2 C)
      (show 0<residualRate x t-residualRate m t+(r-l)/(2*sqrt (1-r^2)) by linarith)]
  linarith only [H]
#print axioms residual_midpoint_bound
end FranklV22YZS7Monotone
