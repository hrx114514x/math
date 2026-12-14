import Suite.PrattResumeEarlyIntegerMean

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3300000

/-- The source's prime model mean of f_z(p) after discarding bad roots.
The progression-count input used here is explicit, and is not derived
from hypothesis P or asserted as a proved upper sieve. -/
theorem pratt_early_prime_good_mean
    (z σ α C : ℝ) (hz : 0≤z) (hz1 : z≤1) (hσ : 0≤σ) (hC : 0≤C)
    (N : ℕ) (hN : 2≤N) (P G : Finset ℕ) (hG : G⊆P)
    (hP : ∀ p∈P,p.Prime∧p≤N) (hP0 : P.Nonempty)
    (hcount : ∀ q∈(Finset.range (N+1)).filter Nat.Prime,
      ((G.filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)≤
        (C*(N:ℝ)/(Real.log N ^ α))/(q:ℝ))
    (hS : Summable (prattEarlySeriesTerm z σ)) :
    (∑ p∈G,prattFullEarlyMass z p)/(P.card:ℝ)≤
      1+(C*(N:ℝ)/(Real.log N ^ α))/(P.card:ℝ)
        *(Real.log N ^ σ *(∑' q : ℕ,prattEarlySeriesTerm z σ q)) := by
  classical
  let S := (Finset.range (N+1)).filter Nat.Prime
  let K := C*(N:ℝ)/(Real.log N ^ α)
  have hLg : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hK : 0≤K := div_nonneg (mul_nonneg hC (by positivity)) (Real.rpow_pos_of_pos hLg _).le
  have hCard : (0:ℝ)<P.card := by exact_mod_cast hP0.card_pos
  have hSub (p : ℕ) (hp : p∈G) : (p-1).primeFactors⊆S := by
    obtain ⟨hPP,hPN⟩ := hP p (hG hp)
    intro q hq
    obtain ⟨hQP,hQd,_⟩ := Nat.mem_primeFactors.mp hq
    have hP2 := hPP.two_le
    have hQ := Nat.le_of_dvd (show 0<p-1 by omega) hQd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hQP⟩
  have H (p : ℕ) (hp : p∈G) : prattFullEarlyMass z p =
      1+z*∑ q∈S,if q∈(p-1).primeFactors then prattFullEarlyMass z q else 0 := by
    rw [pratt_full_early_mass_recurrence z (hP p (hG hp)).1,← Finset.sum_filter]
    have J : (p-1).primeFactors=(S.filter (fun q=>q∈(p-1).primeFactors)) := by
      ext q
      exact ⟨fun h=>Finset.mem_filter.mpr ⟨hSub p hp h,h⟩,fun h=>(Finset.mem_filter.mp h).2⟩
    rw [← J]
  have hExact : (∑ p∈G,prattFullEarlyMass z p) =
      (G.card:ℝ)+z*∑ q∈S,((G.filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)*prattFullEarlyMass z q := by
    rw [Finset.sum_congr rfl H,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hLong : (∑ q∈S,((G.filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)*prattFullEarlyMass z q)
      ≤K*(Real.log N ^ σ*(∑' q : ℕ,prattEarlySeriesTerm z σ q)) := by
    calc
      _ ≤ ∑ q∈S,K*(prattFullEarlyMass z q/(q:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have h0 : 0≤prattFullEarlyMass z q := pratt_early_mass_nonneg z hz q q
        calc
          _ ≤ (K/(q:ℝ))*prattFullEarlyMass z q := mul_le_mul_of_nonneg_right (hcount q hq) h0
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (pratt_early_series_unweight z σ hz hσ hS N hN) hK
  have hLong0 : 0≤∑ q∈S,((G.filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)*prattFullEarlyMass z q :=
    Finset.sum_nonneg fun q _=>mul_nonneg (by positivity) (pratt_early_mass_nonneg z hz q q)
  have hGP : (G.card:ℝ)≤P.card := by exact_mod_cast Finset.card_le_card hG
  have hB : (∑ p∈G,prattFullEarlyMass z p)≤
      P.card+K*(Real.log N ^ σ*(∑' q : ℕ,prattEarlySeriesTerm z σ q)) := by
    rw [hExact]
    exact add_le_add hGP ((mul_le_of_le_one_left hLong0 hz1).trans hLong)
  apply (div_le_iff₀ hCard).mpr
  change (_:ℝ)≤(1+K/(P.card:ℝ)*(Real.log N ^ σ*(∑' q : ℕ,prattEarlySeriesTerm z σ q)))*(P.card:ℝ)
  convert hB using 1
  field_simp [hCard.ne']
  <;> ring

#print axioms pratt_early_prime_good_mean
end
end Pratt
