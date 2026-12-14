import Suite.PrattResumeMertensLogEulerBasic
import Suite.PrattResumeMertensRealResidue

namespace Pratt
open Filter Set
open scoped Topology Classical
noncomputable section

/-- The completely multiplicative real power summand. -/
def prattMertensRealZetaHom (s : ℝ) (hs : 0<s) : ℕ →*₀ ℝ where
  toFun n := (n:ℝ)^(-(1+s))
  map_zero' := by
    rw [Nat.cast_zero]
    exact Real.zero_rpow (by linarith)
  map_one' := by exact_mod_cast Real.one_rpow (-(1+s))
  map_mul' := by
    intro m n
    change (((m*n:ℕ):ℝ)^(-(1+s)))=(m:ℝ)^(-(1+s))*(n:ℝ)^(-(1+s))
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- The exact log Euler product is the actual elementary Dirichlet
sum, with no use of analytic continuation. -/
theorem pratt_mertens_exp_log_euler_eq_real_zeta (s : ℝ) (hs : 0<s) :
    Real.exp (prattMertensLogEuler s)=prattMertensRealZeta s := by
  let h : ℕ →*₀ ℝ := prattMertensRealZetaHom s hs
  let f (p : ℕ) : ℝ := -Real.log (1-(p:ℝ)^(-(1+s)))
  let F (p : Nat.Primes) : ℝ := f p
  have H := pratt_mertens_log_euler_summable s hs
  have sumF : Summable F := by
    have E := H.subtype {p : ℕ | p.Prime}
    refine E.congr ?_
    intro p
    have P : (p:ℕ).Prime := p.prop
    simp [F,f,Function.comp_apply,P]
  have Ef : (∑' p : Nat.Primes,F p)=prattMertensLogEuler s := by
    change (∑' p : {q : ℕ // q.Prime},f p)=_
    calc
      _ = ∑' p : ℕ,({q : ℕ | q.Prime}).indicator f p := tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro n
        by_cases P : n.Prime <;> simp [P,prattMertensLogEuler,f]
  have Hp : Summable (fun n : ℕ=>‖h n‖) := by
    have Hp' := Real.summable_nat_rpow_inv.mpr (by linarith : 1<1+s)
    refine Hp'.congr ?_
    intro n
    change ((n:ℝ)^(1+s))⁻¹=‖(n:ℝ)^(-(1+s))‖
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_neg (Nat.cast_nonneg _)]
  have Term : Real.exp ∘ F = fun p : Nat.Primes => (1-h p)⁻¹ := by
    funext p
    have p1 : (1:ℝ)<(p:ℕ) := by exact_mod_cast p.prop.one_lt
    have V : (p:ℝ)^(-(1+s))<1 := Real.rpow_lt_one_of_one_lt_of_neg p1 (by linarith)
    change Real.exp (-Real.log (1-(p:ℝ)^(-(1+s))))=(1-(p:ℝ)^(-(1+s)))⁻¹
    rw [Real.exp_neg,Real.exp_log (sub_pos.mpr V)]
  have E := sumF.hasSum.rexp.tprod_eq
  rw [Term,Ef,EulerProduct.eulerProduct_completely_multiplicative_tprod Hp] at E
  exact E.symm

/-- The needed logarithmic Abel singularity follows by real
squeezing. Unlike analytic continuation, this depends only on the
elementary real Euler product and a positive integral test. -/
theorem pratt_mertens_log_euler_plus_log_limit_real :
    Tendsto (fun s : ℝ=>prattMertensLogEuler s+Real.log s) (𝓝[>] 0) (𝓝 0) := by
  have X : Tendsto (fun s : ℝ=>Real.exp (prattMertensLogEuler s+Real.log s))
      (𝓝[>] 0) (𝓝 1) := by
    refine pratt_mertens_real_zeta_residue.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    change 0<s at hs
    rw [Real.exp_add,Real.exp_log hs,pratt_mertens_exp_log_euler_eq_real_zeta s hs,mul_comm]
  have T := (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp X
  simpa only [Function.comp_def,Real.log_exp,Real.log_one] using T

#print axioms pratt_mertens_exp_log_euler_eq_real_zeta
#print axioms pratt_mertens_log_euler_plus_log_limit_real
end
end Pratt
