import Suite.PrattResumePrimeDyadBinomialActualProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Exact eventual elementary dyadic lower bound for the sum of
prime logarithms. No PNT is used and the coefficient is arbitrarily
close to log(4)/3 from below. -/
theorem pratt_prime_dyad_log_mass_elementary (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (Real.log 4/3-ε)*(n:ℝ)≤
      ∑ p∈prattSparsePrimeDyad n, Real.log (p:ℝ) := by
  let c : ℝ := ε/4
  have c0 : 0<c := div_pos he (by norm_num)
  have ev := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).def c0
  have tend : Tendsto (fun n : ℕ=>2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [tend.eventually ev,eventually_ge_atTop (4:ℕ)] with n evn hn
  let x : ℝ := n
  let y : ℝ := 2*x
  have x4 : 4≤x := by dsimp [x]; exact_mod_cast hn
  have x0 : 0<x := by linarith
  have y1 : 1<y := by dsimp [y]; linarith
  have y0 : 0<y := by linarith
  have ly0 : 0<Real.log y := Real.log_pos y1
  have root0 := Real.sqrt_nonneg y
  have rootSq : (√y)^2=y := Real.sq_sqrt y0.le
  have rootY : √y≤y := by nlinarith only [y1,root0,rootSq,sq_nonneg (√y-1)]
  have evn' : Real.log y≤c*√y := by
    change ‖Real.log y‖≤c*‖y^(1/2:ℝ)‖ at evn
    rw [←Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ly0.le,abs_of_nonneg root0] at evn
    exact evn
  have smallS : ((Nat.sqrt (2*n):ℕ):ℝ)*Real.log y≤c*y := calc
    _ ≤ √y*Real.log y := mul_le_mul_of_nonneg_right
        (by simpa only [y,x,Nat.cast_mul,Nat.cast_ofNat] using
          (Real.nat_sqrt_le_real_sqrt : ((Nat.sqrt (2*n):ℕ):ℝ)≤√(((2*n:ℕ):ℝ)))) ly0.le
    _ ≤ √y*(c*√y) := mul_le_mul_of_nonneg_left evn' root0
    _ = c*y := by linear_combination c * rootSq
  have smallL : Real.log x≤c*y := calc
    _≤Real.log y := Real.log_le_log x0 (by dsimp [y]; linarith)
    _≤c*√y := evn'
    _≤c*y := mul_le_mul_of_nonneg_left rootY c0.le
  have smallBoth : Real.log x+((Nat.sqrt (2*n):ℕ):ℝ)*Real.log y≤ε*x := by
    rw [show ε=4*c by dsimp [c]; ring]
    dsimp [y] at smallL smallS
    nlinarith only [smallL,smallS]
  have divN : (((2*n/3:ℕ):ℝ))≤2*x/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    dsimp [x]
    exact_mod_cast Nat.div_mul_le_self (2*n) 3
  have qL := mul_le_mul_of_nonneg_right divN (Real.log_nonneg (by norm_num : (1:ℝ)≤4))
  have four := Nat.four_pow_lt_mul_centralBinom n hn
  have bin := pratt_prime_dyad_central_binomial_actual_product n (by omega)
  have Bin : (4:ℝ)^n < x*(y^Nat.sqrt (2*n)*4^(2*n/3))*(∏ p∈prattSparsePrimeDyad n,(p:ℝ)) := by
    have K := four.trans_le (Nat.mul_le_mul_left n bin)
    rw [←mul_assoc] at K
    have R : ((4^n:ℕ):ℝ)<
        ((n*((2*n)^Nat.sqrt (2*n)*4^(2*n/3))*(∏ p∈prattSparsePrimeDyad n,p):ℕ):ℝ) :=
      Nat.cast_lt.mpr K
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat,x,y] using R
  have pp : ∀ p∈prattSparsePrimeDyad n,0<(p:ℝ) := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have V : 0<∏ p∈prattSparsePrimeDyad n,(p:ℝ) := Finset.prod_pos pp
  have Log := Real.log_lt_log (by positivity : 0<(4:ℝ)^n) Bin
  rw [Real.log_pow,Real.log_mul (by positivity) V.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_prod _ _ (fun p hp=>(pp p hp).ne')] at Log
  nlinarith only [Log,smallBoth,qL,show (n:ℝ)=x from rfl]

#print axioms pratt_prime_dyad_log_mass_elementary
end
end Pratt
