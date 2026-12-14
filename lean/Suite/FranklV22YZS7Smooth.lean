import Suite.FranklV22YZS7Projection
namespace FranklV22YZS7Smooth
open Real Finset Filter Topology
open FranklV22YZExteriorGram FranklV22ShiftEntropySeries FranklV22ShiftEntropyConcave
open scoped BigOperators
private theorem power_gap (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (n : ℕ) :
    y^(n+1)-x^(n+1)≤(n+1:ℝ)*y^n*(y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : 0≤y := hx.trans hxy
    have A := mul_le_mul_of_nonneg_left ih hy
    have B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy (n+1)) (sub_nonneg.2 hxy)
    push_cast
    rw [show n+1+1=n+1+1 by rfl, pow_succ y (n+1), pow_succ x (n+1)]
    rw [pow_succ y n] at A B
    rw [pow_succ y n]
    nlinarith only [A,B]

private theorem one_coefficient (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (n : ℕ) :
    coef (n+2)*(x^(n+2-1)-y^(n+2-1))^2≤(y^2)^n*(y-x)^2 := by
  have H := power_gap x y hx hxy n
  have J : 0≤y^(n+1)-x^(n+1) := sub_nonneg.2 (pow_le_pow_left₀ hx hxy _)
  have C := pow_le_pow_left₀ J H 2
  change coef (n+2)*(x^(n+1)-y^(n+1))^2≤(y^2)^n*(y-x)^2
  have K := mul_le_mul_of_nonneg_left C (coef_nonneg (n+2))
  rw [show (y^(n+1)-x^(n+1))^2=(x^(n+1)-y^(n+1))^2 by ring] at K
  refine K.trans ?_
  change (1/((n+1:ℝ)*(n+2)))*(((n+1:ℝ)*y^n*(y-x))^2)≤_
  have Z : 0<(n+1:ℝ)*(n+2) := by positivity
  rw [mul_comm (1/((n+1:ℝ)*(n+2))), mul_one_div]
  apply (div_le_iff₀ Z).2
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
  rw [show n*2=2*n by omega]
  have W : 0≤y^(2*n)*(y-x)^2 := mul_nonneg (pow_nonneg (hx.trans hxy) _) (sq_nonneg _)
  have V := mul_nonneg W (show 0≤(n+1:ℝ) by positivity)
  nlinarith only [V]

set_option maxHeartbeats 4000000 in
theorem kernel_square_distance (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y<1) :
    D x x/(x*x)+D y y/(y*y)-2*(D x y/(x*y))≤(y-x)^2/(1-y^2) := by
  let K := fun N => F x x N+F y y N-2*F x y N
  have hx1 : x≤1 := hxy.trans hy.le
  have hy0 : 0<y := hx.trans_le hxy
  have L (u v : ℝ) (hu : 0<u) (hu1 : u≤1) (hv : 0<v) (hv1 : v≤1) :
      Tendsto (F u v) atTop (𝓝 (D u v/(u*v))) := by
    convert gram_limit hu hu1 hv hv1 using 1
    unfold D
    field_simp [hu.ne',hv.ne']
    ring
  have LK : Tendsto K atTop (𝓝 (D x x/(x*x)+D y y/(y*y)-2*(D x y/(x*y)))) :=
    ((L x x hx hx1 hx hx1).add (L y y hy0 hy.le hy0 hy.le)).sub ((L x y hx hx1 hy0 hy.le).const_mul 2)
  have T : ∀ N, K (N+2)≤(y-x)^2*∑ n∈range N,(y^2)^n := by
    intro N
    have A : K (N+2) = ∑ n∈range (N+2),coef n*(x^(n-1)-y^(n-1))^2 := by
      unfold K F
      rw [mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [A, show N+2=2+N by omega, sum_range_add,mul_sum]
    have Q : (∑ x_1 ∈ range 2, coef x_1 * (x ^ (x_1-1)-y^(x_1-1))^2)=0 := by
      simp [sum_range_succ,coef]
    rw [Q,zero_add]
    apply sum_le_sum
    intro n _
    simpa only [add_comm 2 n, mul_comm ((y-x)^2)] using one_coefficient x y hx.le hxy n
  have Hy : |y^2|<1 := by
    rw [abs_of_nonneg (sq_nonneg y)]
    nlinarith [mul_pos (sub_pos.2 hy) (show 0<1+y by positivity)]
  have LG := (hasSum_geometric_of_abs_lt_one Hy).tendsto_sum_nat.const_mul ((y-x)^2)
  have Shift : Tendsto (fun n : ℕ => n+2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop n).mono (fun m hm=> by omega)
  have LKA := LK.comp Shift
  rw [div_eq_mul_inv]
  exact le_of_tendsto_of_tendsto LKA LG (Eventually.of_forall T)
#print axioms kernel_square_distance
end FranklV22YZS7Smooth
namespace FranklV22YZS7Smooth
open Real Set FranklV22YZExteriorGram FranklV22YZS7Projection
noncomputable def residualRate (x t : ℝ) := orthogonalResidual x t/x
theorem residual_rate_lipschitz (x y t : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y<1)
    (ht : t∈Icc (0:ℝ) 1) (hT : 0<D t t) :
    (residualRate x t-residualRate y t)^2≤(y-x)^2/(1-y^2) := by
  let p := fun a => anchorProjection a t
  let r := fun a => orthogonalResidual a t
  have X : x∈Icc (0:ℝ) 1 := ⟨hx.le,hxy.trans hy.le⟩
  have Y : y∈Icc (0:ℝ) 1 := ⟨hx.le.trans hxy,hy.le⟩
  have Y0 := hx.trans_le hxy
  have P (a : ℝ) : p a^2=(D a t)^2/D t t := by
    change (D a t/sqrt (D t t))^2=_
    rw [div_pow,sq_sqrt hT.le]
  have R (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : r a^2=D a a-p a^2 := by
    change (sqrt (D a a-p a^2))^2=_
    apply sq_sqrt
    rw [P]
    have Q := residual_quadratic a a t ha ha ht hT 1 0
    simpa using Q
  have C : D x y≤p x*p y+r x*r y := actual_anchor_decomposition x y t X Y ht hT
  have K := kernel_square_distance x y hx hxy hy
  have A : (r x/x-r y/y)^2+(p x/x-p y/y)^2≤
      D x x/(x*x)+D y y/(y*y)-2*(D x y/(x*y)) := by
    have Z := mul_le_mul_of_nonneg_right C (show 0≤2/(x*y) by positivity)
    calc
      _ = (r x^2+p x^2)/(x*x)+(r y^2+p y^2)/(y*y) -
          (p x*p y+r x*r y)*(2/(x*y)) := by field_simp [hx.ne',Y0.ne']; ring
      _ = D x x/(x*x)+D y y/(y*y)-(p x*p y+r x*r y)*(2/(x*y)) := by
        rw [R x X,R y Y]
        ring
      _ ≤ _ := by linarith only [Z,show D x y*(2/(x*y))=2*(D x y/(x*y)) by ring]
  change (r x/x-r y/y)^2≤_
  linarith only [A,K,sq_nonneg (p x/x-p y/y)]
#print axioms residual_rate_lipschitz
end FranklV22YZS7Smooth
