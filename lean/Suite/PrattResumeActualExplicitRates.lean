import Suite.PrattResumeActualPathRate
import Suite.PrattResumeExplicitPathRates

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1250000

/-- Actual prime index rates feeding the odd/even pairing. The constant
    is uniform over all starting primes and all allowed path lengths. -/
theorem pratt_prime_path_rates_explicit (τ : ℝ) (hτ : 0≤τ) (hτ₂ : τ≤2) :
    let C := prattExplicitPathRateConstant prattPathSieveConstant 1
    0<C ∧
      (∀ i n, n.Prime → (∑ m∈(prattMultiplierIndex i).filter (fun m=>(m*n+1).Prime),τ/(m:ℝ))≤C) ∧
      (∀ i j n,n.Prime →
        (∑ m∈(prattMultiplierIndex i).filter (fun m=>(m*n+1).Prime),
          (τ/(m:ℝ))*(∑ h∈(prattMultiplierIndex j).filter (fun h=>(h*(m*n+1)+1).Prime),τ/(h:ℝ))) ≤
          C^2*((1:ℝ)/2)^(i-j)) := by
  classical
  have hA : 0≤prattPathSieveConstant := by unfold prattPathSieveConstant; positivity
  have H := pratt_uniform_path_rates_explicit (fun _=>True) Nat.Prime prattScale prattPathSieveConstant 1 τ hA
    (by norm_num) hτ hτ₂ (fun i _=>⟨prattScale_pos i,by rw [one_mul]⟩) (by
      intro i n h hi _ hn
      have HH := pratt_fixed_second_prime_index i n h hi hn
      dsimp only at HH
      have HC := pratt_fixed_index_rate_rewrite i h (prattScale i) (prattScale_pos i)
      have hFilt :
          (prattMultiplierIndex i).filter
              (fun m=>(m*n+1).Prime ∧ (h=0 ∨ (h*(m*n+1)+1).Prime)) =
            (prattMultiplierIndex i).filter (prattTwoStepPrimeTest n h) := by
        ext m
        simp only [Finset.mem_filter,prattTwoStepPrimeTest,Nat.mul_comm n m]
      rw [hFilt]
      exact HH.trans HC)
  simpa only [if_true] using H

/-- Local index rates at any finite small-prime modulus and admitted
    scale cutoff, without replacing the local tests by primality. -/
theorem pratt_local_path_rates_explicit (Y : ℕ) (F τ : ℝ)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2) :
    let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
    let G (n : ℕ) := n.Coprime (prattCutoffModulus Y)
    let C := prattExplicitPathRateConstant prattPathSieveConstant F
    0<C ∧
      (∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),τ/(m:ℝ))≤C) ∧
      (∀ i j n,G n →
        (∑ m∈(B i).filter (fun m=>G (m*n+1)),
          (τ/(m:ℝ))*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),τ/(h:ℝ))) ≤
          C^2*((1:ℝ)/2)^(i-j)) := by
  classical
  let L := Real.log (Y:ℝ)
  let r (i : ℕ) := min (prattScale i) L
  let OK (i : ℕ) := prattScale i≤F*L
  let G (n : ℕ) := n.Coprime (prattCutoffModulus Y)
  have hLp : 0<L := (mul_pos (by norm_num) (Real.log_pos (by norm_num))).trans_le hY
  have hA : 0≤prattPathSieveConstant := by unfold prattPathSieveConstant; positivity
  have hr (i : ℕ) (hi : OK i) : 0<r i ∧ prattScale i≤F*r i := by
    refine ⟨lt_min (prattScale_pos _) hLp,?_⟩
    unfold r
    by_cases H : prattScale i≤L
    · rw [min_eq_left H]
      have H' := mul_le_mul_of_nonneg_right hF (prattScale_pos i).le
      simpa only [one_mul] using H'
    · rw [min_eq_right (le_of_not_ge H)]
      exact hi
  have HF :
      ∀ i n h, 12 ≤ i → OK i → G n →
        (∑ m∈(prattMultiplierIndex i).filter
          (fun m=>G (m*n+1) ∧ (h=0 ∨ G (h*(m*n+1)+1))),1/(m:ℝ))≤
          prattPathSieveConstant*prattScale i*
            (if h=0 then 1/r i else ((h:ℝ)/(h.totient:ℝ))/(r i)^2) := by
    intro i n h hi hOK hn
    have H := pratt_fixed_second_local_index i n h Y hi hY hYp hn
    dsimp only at H
    have HC := pratt_fixed_index_rate_rewrite i h (r i) (hr i hOK).1
    have hFilt :
        (prattMultiplierIndex i).filter (fun m=>G (m*n+1) ∧ (h=0 ∨ G (h*(m*n+1)+1))) =
          (prattMultiplierIndex i).filter (prattTwoStepLocalTest (prattCutoffModulus Y) n h) := by
      ext m
      simp only [Finset.mem_filter,prattTwoStepLocalTest,G,Nat.mul_comm n m]
    rw [hFilt]
    exact H.trans HC
  exact pratt_uniform_path_rates_explicit OK G r prattPathSieveConstant F τ hA hF hτ hτ₂ hr HF

#print axioms pratt_prime_path_rates_explicit
#print axioms pratt_local_path_rates_explicit
end
end Pratt
