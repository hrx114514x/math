import Suite.PrattResumeEulerTimeValuation
import Suite.PrattV14CarmichaelPersistence

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_triangular_sub_sum (v : ℕ) :
    2*Finset.sum (Finset.range v) (fun t => v - t) = v*(v+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have he : Finset.sum (Finset.range (v+1)) (fun t => (v+1) - t) =
        Finset.sum (Finset.range v) (fun t => v - t)+(v+1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
    rw [he]
    nlinarith only [ih]

/-- No missed integer times: seed valuation V persists throughout
the next V time steps of the actual Euler iterate, including the seed. -/
theorem pratt_euler_seed_active (n q k t : ℕ) (hn : 0<n)
    (ht : t<prattEulerV n q k) : phiActive n (t+k) q := by
  apply (pratt_euler_active_iff_val_pos n q (t+k)).mpr
  exact (Nat.sub_pos_of_lt ht).trans_le (pratt_euler_val_at_offset n q k t hn)

theorem pratt_euler_last_ge_seed (n q k first last : ℕ) (hn : 0<n)
    (h : prattEulerFirstLast? n q=some (first,last)) (hV : 0<prattEulerV n q k) :
    k+prattEulerV n q k≤last+1 := by
  have H := (pratt_euler_first_last_spec n q first last hn).mp h
  have hA := pratt_euler_seed_active n q k (prattEulerV n q k-1) hn (by omega)
  have hK := (H.2.2 _ hA).2
  omega

theorem pratt_euler_lifetime_eq_phiLife (n q : ℕ) (hn : 0<n) :
    prattEulerLife n q=phiLife n n q := by
  unfold prattEulerLife phiLife
  congr 1
  ext k
  rw [pratt_euler_prime_times_mem n q k hn,Finset.mem_filter,Finset.mem_range]
  refine ⟨fun h=>⟨?_,h⟩,fun h=>h.2⟩
  have hk := (pratt_euler_prime_times_mem n q k hn).mpr h
  exact (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans (Nat.lt_succ_self _)

theorem pratt_euler_lifetime_log_budget (n : ℕ) (hn : 0<n) :
    ∑ q∈(Finset.range (n+1)).filter Nat.Prime,(prattEulerLife n q:ℝ)*Real.log q≤
      (initialHeight n:ℝ)*Real.log n := by
  simpa only [pratt_euler_lifetime_eq_phiLife n _ hn] using phiLifetime_budget hn n

theorem pratt_phiProduct_val_log_bounds (n q k : ℕ) (hn : 0<n)
    (hV : 0<prattEulerV n q k) :
    2*Real.log (prattEulerV n q k:ℝ)-Real.log 2≤
      Real.log (1+((prattPhiProduct n).factorization q:ℝ)) ∧
    Real.log (1+((prattPhiProduct n).factorization q:ℝ))≤
      2*Real.log (1+(prattEulerLife n q:ℝ)) := by
  let V := prattEulerV n q k
  let A := prattEulerLife n q
  let P := (prattPhiProduct n).factorization q
  have hV0 : (0:ℝ)<V := by exact_mod_cast hV
  have hTri := pratt_phiProduct_factorization_lower_triangle n q k hn
  change Finset.sum (Finset.range V) (fun t => V - t) ≤ P at hTri
  have hNat : V*(V+1)≤2*P := by
    rw [← pratt_triangular_sub_sum]
    exact Nat.mul_le_mul_left 2 hTri
  have HH : (V:ℝ)*((V:ℝ)+1)≤2*(P:ℝ) := by exact_mod_cast hNat
  have hSq : (V:ℝ)^2/2≤1+(P:ℝ) := by nlinarith only [HH,hV0]
  have Hlower := Real.log_le_log (by positivity : 0<(V:ℝ)^2/2) hSq
  rw [Real.log_div (by positivity : (V:ℝ)^2≠0) (by norm_num),Real.log_pow] at Hlower
  have hN := pratt_phiProduct_factorization_upper n q hn
  have hN' : (P:ℝ)≤(A:ℝ)^2 := by exact_mod_cast hN
  have hS : 1+(P:ℝ)≤(1+(A:ℝ))^2 := by nlinarith only [hN',show (0:ℝ)≤A by positivity]
  have Hupper := Real.log_le_log (by positivity : 0<1+(P:ℝ)) hS
  rw [Real.log_pow] at Hupper
  exact ⟨by simpa using Hlower,by simpa using Hupper⟩

/-- Actual Carmichael persistence from a supplied q-adic seed.
The asymmetric decrement at 2 is explicit; there is no Euler-style
additivity over parents or total-product lower claim here. -/
theorem pratt_carmichael_seed_active (n q k t : ℕ) (hn : 0<n) (hq : q.Prime)
    (ht : t*carValuationLoss q < ((groupCarmichael^[k]) n).factorization q) :
    q∈((groupCarmichael^[t+k]) n).primeFactors := by
  have hPres := iterate_groupCarmichael_valuation_lower (groupCarmichael_iterate_pos hn k) t q
  rw [← Function.iterate_add_apply] at hPres
  have hV : 0<((groupCarmichael^[t+k]) n).factorization q := (Nat.sub_pos_of_lt ht).trans_le hPres
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  exact hV.ne'

#print axioms pratt_phiProduct_val_log_bounds
#print axioms pratt_euler_lifetime_log_budget
#print axioms pratt_carmichael_seed_active
end
end Pratt
