import Suite.PrattResumeEarlySeries

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3400000

def prattEarlyWeight (σ : ℝ) (p : ℕ) : ℝ :=
  1/((p:ℝ)*Real.log p ^ σ)

/-- Exact finite weighted renewal identity over the literal predecessor
relation q∣p−1. The upper-sieve estimates for terminal short runs and
last long links are not assumed or replaced by this algebraic identity. -/
theorem pratt_early_finite_renewal (z σ : ℝ) (N : ℕ) :
    (∑ p∈Finset.range N,prattEarlySeriesTerm z σ p)=
      (∑ p∈(Finset.range N).filter Nat.Prime,prattEarlyWeight σ p)+
      z*∑ q∈(Finset.range N).filter Nat.Prime,
        prattFullEarlyMass z q *
          ∑ p∈((Finset.range N).filter Nat.Prime).filter (fun p=>q∈(p-1).primeFactors),
            prattEarlyWeight σ p := by
  classical
  let S := (Finset.range N).filter Nat.Prime
  have hSub (p : ℕ) (hp : p∈S) : (p-1).primeFactors⊆S := by
    obtain ⟨hN,hP⟩ := Finset.mem_filter.mp hp
    intro q hq
    obtain ⟨hQ,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hp2 := hP.two_le
    have hqN := Nat.le_of_dvd (show 0<p-1 by omega) hd
    have hPN := Finset.mem_range.mp hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hQ⟩
  have hMain : (∑ p∈Finset.range N,prattEarlySeriesTerm z σ p)
      =∑ p∈S,prattEarlyWeight σ p*prattFullEarlyMass z p := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · simp [prattEarlySeriesTerm,prattEarlyWeight,hp,div_eq_mul_inv,mul_comm]
    · simp [prattEarlySeriesTerm,hp]
  rw [hMain]
  have H (p : ℕ) (hp : p∈S) :
      prattEarlyWeight σ p*prattFullEarlyMass z p=prattEarlyWeight σ p+
        z*∑ q∈S,if q∈(p-1).primeFactors then prattFullEarlyMass z q*prattEarlyWeight σ p else 0 := by
    have hEq : (p-1).primeFactors=S.filter (fun q=>q∈(p-1).primeFactors) := by
      ext q
      exact ⟨fun h=>Finset.mem_filter.mpr ⟨hSub p hp h,h⟩,fun h=>(Finset.mem_filter.mp h).2⟩
    rw [pratt_full_early_mass_recurrence z (Finset.mem_filter.mp hp).2,
      ← Finset.sum_filter,← hEq,← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl H,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro q _
  change (∑ p∈S,if q∈(p-1).primeFactors then prattFullEarlyMass z q*prattEarlyWeight σ p else 0)
    = prattFullEarlyMass z q * ∑ p∈S.filter (fun p=>q∈(p-1).primeFactors),prattEarlyWeight σ p
  rw [Finset.mul_sum,← Finset.sum_filter]

#print axioms pratt_early_finite_renewal
end
end Pratt
