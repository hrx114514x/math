import Suite.FranklV22ShiftSeriesEndpoint
import Suite.FranklV22ShiftEntropyConcave
import Suite.FranklV22ShiftKernel

namespace FranklV22ShiftEntropyClosed
open Finset Filter FranklV22ShiftKernel FranklV22ShiftEntropySeries FranklV22ShiftMomentConcavity
open scoped Topology

open FranklV22ShiftEntropyConcave FranklV22ShiftSeriesEndpoint

/-- Include endpoint products equal to 1, where the coefficient sum telescopes. -/
theorem closed_limit (k x y : ℝ) (hx : 0≤x) (hx1 : x≤1) (hy : 0≤y) (hy1 : y≤1)
    (hxy : x*y≤1) :
    Tendsto (fun N => x*v k y+v k x*y - ∑ n∈range N,coef n*(x*y)^n) atTop
      (𝓝 (h (x*y)-k*(x*y))) := by
  rcases eq_or_lt_of_le hxy with he | he
  · have hex : x=1 := by
      have := mul_le_mul_of_nonneg_left hy1 hx
      linarith
    have hey : y=1 := by simpa [hex] using he
    subst x
    subst y
    simp only [one_mul,mul_one,one_pow]
    have heq : v k 1+v k 1-1 = h 1-k := by simp [v,h]
    rw [←heq]
    exact tendsto_const_nhds.sub series_endpoint
  · exact entropy_limit k x y hx hy he

/-- SHIFT §3: actual fixed-mean deficit is concave on finite forecasts
whose support lies in [0,1]; the comparison function L is arbitrary. -/
theorem entropy_kernel_concave {J : Type*} [Fintype J] (x L p q : J→ℝ) (k m : ℝ)
    (hx : ∀ i, 0≤x i ∧ x i≤1)
    (hp : ∑ i,p i*x i=m) (hq : ∑ i,q i*x i=m)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    let f := fun z => h z-k*z
    a*functional f x L p+b*functional f x L q ≤ functional f x L (blend a b p q) := by
  let f := fun z => h z-k*z
  change a*functional f x L p+b*functional f x L q ≤ functional f x L (blend a b p q)
  have he : ∀ i j, Tendsto (fun N => x i*v k (x j)+v k (x i)*x j -
        ∑ n∈range N,coef n*(x i*x j)^n) atTop (𝓝 (f (x i*x j))) := by
    intro i j
    apply closed_limit k _ _ (hx i).1 (hx i).2 (hx j).1 (hx j).2
    calc x i*x j ≤ x i*1 := mul_le_mul_of_nonneg_left (hx j).2 (hx i).1
      _ = x i := mul_one _
      _ ≤ 1 := (hx i).2
  have hr : ∑ i,blend a b p q i*x i=m := by
    unfold blend
    simp only [add_mul, mul_assoc, sum_add_distrib, ←mul_sum,hp,hq]
    rw [←add_mul,hab,one_mul]
  exact moment_expansion_concave coef x (fun i => 2*m*v k (x i)-L i) p q
    (functional f x L) ha hb hab coef_nonneg
    (kernel_expansion f coef x (v k ∘ x) L p m hp he)
    (kernel_expansion f coef x (v k ∘ x) L q m hq he)
    (kernel_expansion f coef x (v k ∘ x) L (blend a b p q) m hr he)

end FranklV22ShiftEntropyClosed
#print axioms FranklV22ShiftEntropyClosed.entropy_kernel_concave
