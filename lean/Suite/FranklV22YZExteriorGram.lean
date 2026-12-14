import Suite.FranklV22ShiftKernelJensen
import Suite.FranklV22ShiftSeriesEndpoint

namespace FranklV22YZExteriorGram
open Finset Filter Real FranklV22ShiftEntropyConcave FranklV22ShiftEntropySeries
open FranklV22ShiftKernelJensen FranklV22ShiftSeriesEndpoint
open scoped Topology
noncomputable section

def D (x y : ℝ) := x*h y+y*h x-h (x*y)
def da (z : ℝ) (N : ℕ) := ∑ n∈range N,coef n*z^(n-1)
def F (x y : ℝ) (N : ℕ) := ∑ n∈range N,coef n*(1-x^(n-1))*(1-y^(n-1))

theorem da_limit {z : ℝ} (hz : 0<z) (hz1 : z≤1) :
    Tendsto (da z) atTop (𝓝 (1-log z-h z/z)) := by
  have hh := cut_limit 0 z hz hz1
  have ht := (tendsto_const_nhds (x:=1-log z)).sub hh
  convert ht using 1
  · ext N
    unfold da cut
    ring
  · unfold kfun
    ring

theorem gram_limit {x y : ℝ} (hx : 0<x) (hx1 : x≤1) (hy : 0<y) (hy1 : y≤1) :
    Tendsto (F x y) atTop (𝓝 (h x/x+h y/y-h (x*y)/(x*y))) := by
  have hxy : x*y≤1 := (mul_le_mul_of_nonneg_left hy1 hx.le).trans (by simpa using hx1)
  have ht := (((series_endpoint.sub (da_limit hx hx1)).sub (da_limit hy hy1)).add
    (da_limit (mul_pos hx hy) hxy))
  convert ht using 1
  · ext N
    unfold F da
    simp only [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rw [mul_pow]
    ring
  · rw [log_mul hx.ne' hy.ne']
    ring

/-- The elementary Gram inequality supporting YZ v1 exterior debit
in Appendix B.2 Step 3, with the true binary entropy. -/
theorem exterior_gram {x y : ℝ} (hx : 0≤x) (hx1 : x≤1) (hy : 0≤y) (hy1 : y≤1) :
    D x y ≤ sqrt (D x x)*sqrt (D y y) := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [D,h]
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp [D,h]
  have hG (a b : ℝ) (ha : 0<a) (ha1 : a≤1) (hb : 0<b) (hb1 : b≤1) :
      Tendsto (fun N => a*b*F a b N) atTop (𝓝 (D a b)) := by
    convert (gram_limit ha ha1 hb hb1).const_mul (a*b) using 1
    unfold D
    field_simp [ha.ne',hb.ne']
    ring
  have ha := hG x x hx hx1 hx hx1
  have hb := hG y y hy hy1 hy hy1
  have hab := hG x y hx hx1 hy hy1
  apply le_of_tendsto_of_tendsto hab (continuous_sqrt.continuousAt.tendsto.comp ha |>.mul
    (continuous_sqrt.continuousAt.tendsto.comp hb))
  apply Eventually.of_forall
  intro N
  let f := fun n => x*sqrt (coef n)*(1-x^(n-1))
  let g := fun n => y*sqrt (coef n)*(1-y^(n-1))
  have he₁ : (∑ n∈range N,f n*g n)=x*y*F x y N := by
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    unfold f g
    have hh := sq_sqrt (coef_nonneg n)
    nlinarith only [congrArg (fun s => x*y*(1-x^(n-1))*(1-y^(n-1))*s) hh]
  have he₂ (z : ℝ) : (∑ n∈range N,(z*sqrt (coef n)*(1-z^(n-1)))^2)=z*z*F z z N := by
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_pow,mul_pow,sq_sqrt (coef_nonneg n)]
    ring
  have hs := sum_mul_sq_le_sq_mul_sq (range N) f g
  rw [he₁] at hs
  dsimp only [f,g] at hs
  rw [he₂,he₂] at hs
  have hnn (z : ℝ) : 0≤z*z*F z z N := by
    rw [←he₂]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  change (x*y*F x y N)^2≤(sqrt (x*x*F x x N)*sqrt (y*y*F y y N))^2
  rw [show (sqrt (x*x*F x x N)*sqrt (y*y*F y y N))^2 =
      (x*x*F x x N)*(y*y*F y y N) by
        rw [mul_pow,sq_sqrt (hnn x),sq_sqrt (hnn y)]]
  simpa only [mul_pow] using hs

end
end FranklV22YZExteriorGram
#print axioms FranklV22YZExteriorGram.exterior_gram
