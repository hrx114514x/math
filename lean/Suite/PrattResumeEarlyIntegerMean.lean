import Suite.PrattResumeEarlySeries
import Suite.PrattResumeEarlyUpperNet
import Mathlib.Data.Nat.Factorization.Basic

namespace Pratt
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 3400000

/-- Exact uniform positive-integer mean before dividing by the sample
cardinality. The number of occurrences of p is literally floor(N/p). -/
theorem pratt_early_integer_sum_exact (z : ℝ) (N : ℕ) :
    (∑ j∈Finset.range N,prattEarlySum z (j+1)) =
      ∑ p∈(Finset.range (N+1)).filter Nat.Prime,(N/p:ℕ)*prattFullEarlyMass z p := by
  classical
  let S := (Finset.range (N+1)).filter Nat.Prime
  have hFactors (j : ℕ) (hj : j∈Finset.range N) :
      (j+1).primeFactors=S.filter (fun p=>p∣j+1) := by
    ext p
    simp only [S,Finset.mem_filter,Finset.mem_range]
    constructor
    · intro H
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp H
      have hn := Nat.le_of_dvd (show 0<j+1 by omega) hd
      have hJ := Finset.mem_range.mp hj
      exact ⟨⟨by omega,hp⟩,hd⟩
    · rintro ⟨⟨_,hp⟩,hd⟩
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hF (j : ℕ) (hj : j∈Finset.range N) :
      prattEarlySum z (j+1)=∑ p∈S,if p∣j+1 then prattFullEarlyMass z p else 0 := by
    unfold prattEarlySum
    rw [hFactors j hj,Finset.sum_filter]
  calc
    _ = ∑ j∈Finset.range N,∑ p∈S,if p∣j+1 then prattFullEarlyMass z p else 0 := Finset.sum_congr rfl hF
    _ = ∑ p∈S,∑ j∈Finset.range N,if p∣j+1 then prattFullEarlyMass z p else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples,nsmul_eq_mul]

/-- Source integer-model mean inequality on the literal finite uniform
sample n∈{1,…,N}, conditional only on the displayed series. -/
theorem pratt_early_integer_mean_from_series (z σ : ℝ) (N : ℕ) (hN : 2≤N)
    (hz : 0≤z) (hσ : 0≤σ) (hSum : Summable (prattEarlySeriesTerm z σ)) :
    (∑ j∈Finset.range N,prattEarlySum z (j+1))/(N:ℝ)≤
      Real.log N ^ σ * (∑' p : ℕ,prattEarlySeriesTerm z σ p) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  rw [pratt_early_integer_sum_exact]
  calc
    _ ≤ ∑ p∈(Finset.range (N+1)).filter Nat.Prime,prattFullEarlyMass z p/(p:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hp
      have hP : p.Prime := (Finset.mem_filter.mp hp).2
      have hP0 : (0:ℝ)<p := by exact_mod_cast hP.pos
      have hDP : (N/p:ℕ)*p≤N := Nat.div_mul_le_self N p
      have hD : ((N/p:ℕ):ℝ)*(p:ℝ)≤N := by exact_mod_cast hDP
      have hM : 0≤prattFullEarlyMass z p := pratt_early_mass_nonneg z hz p p
      apply (div_le_div_iff₀ hN0 hP0).mpr
      have H := mul_le_mul_of_nonneg_right hD hM
      nlinarith only [H]
    _ ≤ _ := pratt_early_series_unweight z σ hz hσ hSum N hN

/-- The literal finite exceptional proportion at any positive level.
Combines the exact mean with a directly proved finite Markov bound. -/
theorem pratt_early_integer_bad_proportion (z σ a : ℝ) (N : ℕ) (hN : 2≤N)
    (hz : 0≤z) (hσ : 0≤σ) (ha : 0<a) (hSum : Summable (prattEarlySeriesTerm z σ)) :
    (((Finset.range N).filter (fun j=>a<prattEarlySum z (j+1))).card:ℝ)/(N:ℝ)≤
      (Real.log N ^ σ * (∑' p : ℕ,prattEarlySeriesTerm z σ p))/a := by
  classical
  let B := (Finset.range N).filter (fun j=>a<prattEarlySum z (j+1))
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNon (j : ℕ) : 0≤prattEarlySum z (j+1) :=
    Finset.sum_nonneg fun p _=>pratt_early_mass_nonneg z hz p p
  have hB : (B.card:ℝ)*a≤∑ j∈Finset.range N,prattEarlySum z (j+1) := by
    calc
      _ = ∑ _j∈B,a := by simp
      _ ≤ ∑ j∈B,prattEarlySum z (j+1) := Finset.sum_le_sum fun j hj=>(Finset.mem_filter.mp hj).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>hNon j)
  have H := (div_le_div_of_nonneg_right hB hN0.le).trans
    (pratt_early_integer_mean_from_series z σ N hN hz hσ hSum)
  apply (le_div_iff₀ ha).mpr
  convert H using 1
  ring

#print axioms pratt_early_integer_sum_exact
#print axioms pratt_early_integer_bad_proportion
end
end Pratt
