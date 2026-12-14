import Suite.PrattV14EulerProfile
import Mathlib.Algebra.GeomSum

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem finite_geometric_inverse_bound (x : ℝ) (hx : 0≤x) (hx1 : x<1) (N : ℕ) :
    (∑ j∈Finset.range N,x^j) ≤ (1-x)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

/-- Elementary finite Euler product domination: the complete product
    over primes p≤N is at most 1/log(N+1), unconditionally. -/
theorem pratt_complete_prime_density_upper (N : ℕ) (hN : 0<N) :
    (∏ p∈cutoffPrimes N,(1-(p:ℝ)⁻¹)) ≤ (Real.log ((N+1:ℕ):ℝ))⁻¹ := by
  classical
  let P := ↥(cutoffPrimes N)
  let H (a : P→Fin (N+1)) : ℝ := ∏ p:P,((p.val:ℝ)⁻¹)^(a p).val
  have Hval (n : Fin N) : H (harmonicEulerProfile N n)=((n.val+1:ℕ):ℝ)⁻¹ := by
    unfold H
    simp_rw [inv_pow,Finset.prod_inv_distrib,← Nat.cast_pow,← Nat.cast_prod]
    rw [harmonicEulerProfile_prod]
  have HS :
      (∑ n : Fin N,((n.val+1:ℕ):ℝ)⁻¹) ≤ ∑ a : P→Fin (N+1),H a := by
    calc
      _ = ∑ a∈(Finset.univ : Finset (Fin N)).image (harmonicEulerProfile N),H a := by
        rw [Finset.sum_image (harmonicEulerProfile_inj N).injOn]
        simp_rw [Hval]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _=>Finset.prod_nonneg (fun p _=>by positivity))
  have Hlog := harmonic_finset_log_lower N
  rw [← Fin.sum_univ_eq_sum_range] at Hlog
  have hpos : 0 < Real.log ((N+1:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hN)
  have hP (p : P) : p.val.Prime := (Finset.mem_filter.mp p.prop).2
  have hp (p : P) : (0:ℝ)<(p.val:ℝ) := by exact_mod_cast (hP p).pos
  have hb (p : P) : (p.val:ℝ)⁻¹<1 := by
    rw [← one_div,div_lt_iff₀ (hp p),one_mul]
    exact_mod_cast (hP p).one_lt
  have HM :
      (∑ a : P→Fin (N+1),H a) ≤ ∏ p:P,(1-(p.val:ℝ)⁻¹)⁻¹ := by
    unfold H
    have HX := Fintype.prod_sum (fun (p : P) (j : Fin (N+1)) => ((p.val:ℝ)⁻¹)^j.val)
    rw [← HX]
    apply Finset.prod_le_prod
    · intro p _
      exact Finset.sum_nonneg (fun j _ =>by positivity)
    · intro p _
      rw [Fin.sum_univ_eq_sum_range]
      exact finite_geometric_inverse_bound _ (by positivity) (hb p) _
  have HF := Hlog.trans (HS.trans HM)
  rw [Finset.prod_inv_distrib,Finset.prod_coe_sort _ (fun p : ℕ => 1-(p:ℝ)⁻¹)] at HF
  calc
    _ = ((∏ p∈cutoffPrimes N,(1-(p:ℝ)⁻¹))⁻¹)⁻¹ := by simp
    _ ≤ _ := inv_anti₀ hpos HF

#print axioms pratt_complete_prime_density_upper
end
end Pratt
