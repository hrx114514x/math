import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesFactorBandPrime

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Source positive-proportion-to-high-probability step: once lower
successful labels have reciprocal mass cT, the prime dyad's non-hit
count is at most 20N/(cT), with only the genuine BV modulus budget.
No upper bound on the mean or independence premise is needed. -/
theorem pratt_seed_prefix_nohit_prime_dyad (M D : ℕ) (P : Finset ℕ) (c T : ℝ)
    (hP : ∀ q∈P,q.Prime) (hD : ∀ q∈P,q≤D)
    (hDD : ∀ q∈P,∀ r∈P,q≠r→q*r≤D)
    (hBV : prattSeedBVBudget M D≤((prattSeedPrimeDyad M).card:ℝ))
    (hT : 2≤c*T) (hMass : c*T≤∑ q∈P,1/(q:ℝ)) :
    ((prattFactorBandFew (prattSeedPrimeDyad M) P (fun p=>p-1) 1).card:ℝ)≤
      20*((prattSeedPrimeDyad M).card:ℝ)/(c*T) := by
  let S := prattSeedPrimeDyad M
  let μ := ∑ q∈P,1/((q:ℝ)-1)
  let N := (S.card:ℝ)
  let F := ((prattFactorBandFew S P (fun p=>p-1) 1).card:ℝ)
  have hMu : c*T≤μ := by
    apply hMass.trans
    apply Finset.sum_le_sum
    intro q hq
    have hq2 : (2:ℝ)≤q := by exact_mod_cast (hP q hq).two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hM2 : 2≤μ := hT.trans hMu
  have hh : (1:ℝ)≤μ := by linarith only [hM2]
  have H := pratt_factor_band_prime_shift_few_count M D 1 P hP hD hDD
    (by simpa only [Nat.cast_one] using hh)
  dsimp only at H
  rw [Nat.cast_one] at H
  change (μ-1)^2*F≤N*μ+(3+2*μ)*prattSeedBVBudget M D at H
  have hFin : (μ-1)^2*F≤5*μ*N := by
    have HB := mul_le_mul_of_nonneg_left hBV (show 0≤3+2*μ by linarith)
    have HC := mul_le_mul_of_nonneg_right (show μ+(3+2*μ)≤5*μ by linarith) (show 0≤N by positivity)
    change (3+2*μ)*prattSeedBVBudget M D≤(3+2*μ)*N at HB
    linarith only [H,HB,HC]
  have hSq : (μ/2)^2≤(μ-1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have HH := (mul_le_mul_of_nonneg_right hSq (show 0≤F by positivity)).trans hFin
  have hμ0 : 0<μ := by linarith
  have hFT : F≤20*N/μ := by
    apply (le_div_iff₀ hμ0).mpr
    apply (mul_le_mul_right hμ0).mp
    nlinarith only [HH]
  exact hFT.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hMu)

/-- The preceding-depth successful factor prefix gives actual
next-depth successes, hence a dyadic unsuccessful-prime count. -/
theorem pratt_seed_prefix_unsuccessful_prime_dyad (X M D j : ℕ)
    (e : PrattIteratesSeedChoice) (P : Finset ℕ) (c T : ℝ)
    (hj : 2≤j) (hP : ∀ q∈P,q.Prime)
    (hSucc : ∀ q∈P,PrattIteratesSeedAt X e (j-1) q)
    (hD : ∀ q∈P,q≤D) (hDD : ∀ q∈P,∀ r∈P,q≠r→q*r≤D)
    (hBV : prattSeedBVBudget M D≤((prattSeedPrimeDyad M).card:ℝ))
    (hT : 2≤c*T) (hMass : c*T≤∑ q∈P,1/(q:ℝ)) :
    ((((prattSeedPrimeDyad M).filter (fun p=>¬PrattIteratesSeedAt X e j p)).card):ℝ)≤
      20*((prattSeedPrimeDyad M).card:ℝ)/(c*T) := by
  have H := pratt_seed_prefix_nohit_prime_dyad M D P c T hP hD hDD hBV hT hMass
  apply le_trans _ H
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hS,hF⟩ := Finset.mem_filter.mp hp
  have hpP : p.Prime := (Finset.mem_filter.mp hS).2
  apply Finset.mem_filter.mpr
  refine ⟨hS,?_⟩
  change ((P.filter (fun q=>q∣p-1)).card)<1
  by_contra! h
  obtain ⟨q,hq⟩ := Finset.card_pos.mp h
  obtain ⟨hqP,hqd⟩ := Finset.mem_filter.mp hq
  exact hF (pratt_seed_success_prime_shift X j q p e hj (hP q hqP) hpP hqd (hSucc q hqP))

#print axioms pratt_seed_prefix_unsuccessful_prime_dyad
end
end Pratt

