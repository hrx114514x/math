import Suite.PrattV40QuantitativeActualTargetUnionSetup
import Suite.PrattV40QuantitativeActualGeometricGainFromMulti

namespace QuantitativePratt
open Classical
noncomputable section

theorem source_target_union_inside_cutoff (n k : ℕ) (T : Finset ℕ) (y : ℝ)
    (hT : sourceAllPrimesThrough T y)
    (hy : (2:ℝ)*((1000:ℝ)^(k-1)*n) ≤ y) :
    sourceTargetPrimeUnion n k ⊆ T := by
  intro p hp
  obtain ⟨hP,_,hU⟩ := source_target_union_primes n k p hp
  have q : (p:ℝ) ≤ (2:ℝ)*((1000:ℝ)^(k-1)*n) := by exact_mod_cast hU
  exact (hT p).mpr ⟨hP,q.trans hy⟩

theorem source_virtual_prime_member_two {P : Finset ℕ} (y n : ℝ)
    (hT : sourceAllPrimesThrough P y) (hy : 2 ≤ y) (hn : 4 ≤ n) :
    2 ∈ P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n) := by
  refine Finset.mem_filter.mpr ⟨(hT 2).mpr ⟨by decide,by norm_num; linarith⟩,?_⟩
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simp; linarith)

theorem source_target_prime_outside_low (n : ℝ) (hn : 1 < n) (P : Finset ℕ) (p : ℕ)
    (hp : n ≤ (p:ℝ)) :
    p ∉ P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n) := by
  intro h
  have H := (Finset.mem_filter.mp h).2
  have hn0 : 0 ≤ n := by linarith
  have he := Real.sq_sqrt hn0
  nlinarith [Real.sqrt_nonneg n, mul_nonneg (show 0≤Real.sqrt n - n by linarith)
    (show 0 ≤ Real.sqrt n+n by positivity)]

#print axioms source_target_union_inside_cutoff
#print axioms source_virtual_prime_member_two
end
end QuantitativePratt
