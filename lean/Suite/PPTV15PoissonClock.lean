import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def poissonLowerMass (lam : ℝ) (K : ℕ) : ℝ :=
  ∑ n∈Finset.range K, Real.exp (-lam)*lam^n/n.factorial

theorem real_exp_series (x : ℝ) : Real.exp x=∑' n : ℕ,x^n/n.factorial := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem poisson_lower_chernoff (lam a : ℝ) (K : ℕ) (hlam : 0≤lam) (ha : 0≤a) :
    poissonLowerMass lam K ≤ Real.exp (a*K+lam*(Real.exp (-a)-1)) := by
  classical
  let y := lam*Real.exp (-a)
  have y0 : 0≤y := mul_nonneg hlam (Real.exp_pos _).le
  have hsum : Summable (fun n : ℕ => y^n/(n.factorial:ℝ)) :=
    NormedSpace.expSeries_div_summable ℝ y
  have hm (n : ℕ) (hn : n∈Finset.range K) :
      Real.exp (-lam)*lam^n/n.factorial ≤ Real.exp (a*K-lam)*(y^n/n.factorial) := by
    have hN : (n:ℝ)≤K := by exact_mod_cast (Finset.mem_range.mp hn).le
    have e : Real.exp (-lam)≤Real.exp (a*K-lam)*Real.exp (-a)^n := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hN ha]
    have h := mul_le_mul_of_nonneg_right e (by positivity : 0≤lam^n/(n.factorial:ℝ))
    simpa only [y,mul_pow] using (show Real.exp (-lam)*lam^n/n.factorial ≤
        Real.exp (a*K-lam)*((lam^n*Real.exp (-a)^n)/n.factorial) from by
          convert h using 1 <;> ring)
  calc
    _ ≤ ∑ n∈Finset.range K, Real.exp (a*K-lam)*(y^n/n.factorial) :=
      Finset.sum_le_sum hm
    _ = Real.exp (a*K-lam)*(∑ n∈Finset.range K, y^n/n.factorial) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (a*K-lam)*Real.exp y := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [real_exp_series]
      exact hsum.sum_le_tsum _ (fun n _ => by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [y]; ring

/-- Explicit exponential lower-tail bound for the manuscript's clock
mean lam=(1+η)K, for arbitrary positive η (in particular 1/(2m)). -/
theorem fast_clock_lower_tail (η : ℝ) (hη : 0<η) (K : ℕ) :
    poissonLowerMass ((1+η)*K) K ≤ Real.exp (-(η^2/(4*(1+η/2)))*K) := by
  let a := η/2
  let lam := (1+η)*K
  have a0 : 0≤a := by dsimp [a]; positivity
  have ap : 0<1+a := by linarith
  have lam0 : 0≤lam := by dsimp [lam]; positivity
  have e : Real.exp (-a)≤1/(1+a) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ ap (Real.add_one_le_exp a |> fun h => by simpa [add_comm] using h)
  have b := poisson_lower_chernoff lam a K lam0 a0
  apply b.trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ a*K+lam*(1/(1+a)-1) := by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right e 1) lam0]
    _ = _ := by dsimp [a,lam]; field_simp; ring

#print axioms fast_clock_lower_tail
end
end LeanSuite.PPTSlot
