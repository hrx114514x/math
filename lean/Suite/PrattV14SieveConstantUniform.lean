import Suite.PrattV14EulerPrimeProduct
import Suite.PrattV14PrimeMassWindow
import Suite.PrattV14SieveActualDensity

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem geometricDensityTail_uniform (J C : ℕ) (s : Fin J→ℝ)
    (hs : ∀ i,s i≤6) :
    (∑ i,Real.exp (4*s i)/(2:ℝ)^(2*(C+i.val))) ≤
      (4/3:ℝ)*Real.exp 24/(4:ℝ)^C := by
  let W := Real.exp 24/(4:ℝ)^C
  have hw : 0≤W := by dsimp [W]; positivity
  have HB (i : Fin J) : Real.exp (4*s i)/(2:ℝ)^(2*(C+i.val)) ≤ W * (1/4:ℝ)^i.val := by
    have H : Real.exp (4*s i)≤Real.exp 24 := Real.exp_le_exp.mpr (by linarith [hs i])
    have He : (2:ℝ)^(2*(C+i.val))=(4:ℝ)^C*(4:ℝ)^i.val := by
      rw [pow_mul,pow_add]
      norm_num
    rw [He]
    calc
      _ ≤ Real.exp 24/((4:ℝ)^C*(4:ℝ)^i.val) := div_le_div_of_nonneg_right H (by positivity)
      _ = _ := by
        unfold W
        rw [div_pow,one_pow]
        field_simp [show (4:ℝ)^C≠0 by positivity,
          show (4:ℝ)^i.val≠0 by positivity]
  calc
    _ ≤ ∑ i : Fin J,W * (1/4:ℝ)^i.val := Finset.sum_le_sum (fun i _=>HB i)
    _ = W * ∑ n∈Finset.range J,(1/4:ℝ)^n := by
      rw [Finset.mul_sum]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => W*(1/4:ℝ)^i) J
    _ ≤ W*((1-(1/4:ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (finite_geometric_inverse_bound _ (by norm_num) (by norm_num) J) hw
    _ = _ := by unfold W; norm_num; ring

/-- The actual main coefficient from the manuscript is O(1/log N)
    with explicit constants, provided the bands cover exactly p≤N and
    each band reciprocal mass has the elementary uniform bound 6. -/
theorem sieveConductorCoefficient_one_uniform (J C N : ℕ) (hN : 0<N)
    (B : Fin J→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hC : bandUnion B = cutoffPrimes N)
    (hM : ∀ i, (∑ p∈B i,(p:ℝ)⁻¹)≤6) :
    ‖sieveConductorCoefficient (B:=B) (K:=fun i=>C+i.val) 1‖ ≤
      (Real.log ((N+1:ℕ):ℝ))⁻¹ * Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C) := by
  have HS := sieveConductorCoefficient_one_density_upper B (fun i=>C+i.val) hP hB
  have hEq : (∏ i, ∏ p∈B i,(1-(p:ℝ)⁻¹)) =
      ∏ p∈cutoffPrimes N,(1-(p:ℝ)⁻¹) := by
    rw [← hC]
    unfold bandUnion
    symm
    exact Finset.prod_biUnion (fun i _ j _ hij=>hB i j hij)
  rw [hEq] at HS
  apply HS.trans
  apply mul_le_mul (pratt_complete_prime_density_upper N hN)
    (Real.exp_le_exp.mpr (geometricDensityTail_uniform J C _ hM)) (by positivity)
  have H : (1:ℝ)<((N+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ hN
  exact inv_nonneg.mpr (Real.log_pos H).le

#print axioms geometricDensityTail_uniform
#print axioms sieveConductorCoefficient_one_uniform
end
end Pratt
