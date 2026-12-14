import Suite.PrattResumeIndexFromDyads
import Suite.PrattResumeMultiplierScaleBounds

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

def prattCutoffModulus (Y : ℕ) : ℕ := ∏ p∈cutoffPrimes Y,p

/-- Harmonic prime-test bound on one complete log-scale index, with
    second multiplier held fixed (zero means no second step). -/
theorem pratt_fixed_second_prime_index (i n h : ℕ) (hi : 12 ≤ i) (hn : n.Prime) :
    let t := prattScale i/3904
    (∑ m∈(prattMultiplierIndex i).filter (prattTwoStepPrimeTest n h),1/(m:ℝ)) ≤
      ((2:ℝ)*2^i)*(128*Real.exp 2*
        (if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2)) := by
  classical
  let t := prattScale i/3904
  let K := 128*Real.exp 2*(if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2)
  have htL : Real.log 2≤t := (le_div_iff₀ (by norm_num : (0:ℝ)<3904)).mpr
    (by simpa only [mul_comm] using prattScale_large i hi)
  have ht0 : 0<t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le htL
  have hK : 0≤K := by unfold K; split <;> positivity
  apply pratt_index_from_dyad_counts i (prattTwoStepPrimeTest n h) K hK _ (Finset.Subset.refl _)
  intro d hd
  let M : ℕ := 2^d
  have hT : 1952*t≤Real.log (M:ℝ) := by
    rw [show 1952*t=prattScale i/2 by unfold t; ring]
    exact prattIndexDyads_log_lower i d (by omega) hd
  have H := pratt_dyadic_two_step_prime M n h t (by unfold M; positivity) hn htL hT
  dsimp only
  change _≤(M:ℝ)*K
  exact H.trans_eq (by unfold K; ring)

/-- The same literal index bound with local admissibility modulo the
    actual small-prime product. Using min(V,log Y) selects the local sieve
    cutoff and never treats prime and coprime tests interchangeably. -/
theorem pratt_fixed_second_local_index (i n h Y : ℕ) (hi : 12 ≤ i)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ))
    (hYp : 0<Y)
    (hn : n.Coprime (prattCutoffModulus Y)) :
    let t := min (prattScale i) (Real.log (Y:ℝ))/3904
    (∑ m∈(prattMultiplierIndex i).filter (prattTwoStepLocalTest (prattCutoffModulus Y) n h),
      1/(m:ℝ)) ≤
      ((2:ℝ)*2^i)*(128*Real.exp 2*
        (if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2)) := by
  classical
  let W := min (prattScale i) (Real.log (Y:ℝ))
  let t := W/3904
  let K := 128*Real.exp 2*(if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2)
  have hWL : 3904*Real.log 2≤W := le_min (prattScale_large i hi) hY
  have htL : Real.log 2≤t := (le_div_iff₀ (by norm_num : (0:ℝ)<3904)).mpr
    (by simpa only [mul_comm] using hWL)
  have ht0 : 0<t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le htL
  have hK : 0≤K := by unfold K; split <;> positivity
  have hExp : Real.exp t≤(Y:ℝ) := by
    rw [←Real.exp_log (show (0:ℝ)<Y by exact_mod_cast hYp)]
    apply Real.exp_le_exp.mpr
    have H := min_le_right (prattScale i) (Real.log (Y:ℝ))
    change W≤_ at H
    have Ht : W=3904*t := by unfold t; ring
    rw [Ht] at H
    linarith only [H,ht0]
  have hSupp (p : ℕ) (hp : p∈cutoffPrimes ⌊Real.exp t⌋₊) :
      p∣prattCutoffModulus Y := by
    unfold prattCutoffModulus
    apply Finset.dvd_prod_of_mem id
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    have hNat := Nat.le_of_lt_succ (Finset.mem_range.mp h1)
    have hpr := (show (p:ℝ)≤⌊Real.exp t⌋₊ by exact_mod_cast hNat).trans
      ((Nat.floor_le (Real.exp_pos _).le).trans hExp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by exact_mod_cast hpr)),h2⟩
  apply pratt_index_from_dyad_counts i (prattTwoStepLocalTest (prattCutoffModulus Y) n h)
    K hK _ (Finset.Subset.refl _)
  intro d hd
  let M : ℕ := 2^d
  have hT : 1952*t≤Real.log (M:ℝ) := by
    have HH : W≤prattScale i := min_le_left _ _
    rw [show 1952*t=W/2 by unfold t; ring]
    exact (div_le_div_of_nonneg_right HH (by norm_num)).trans
      (prattIndexDyads_log_lower i d (by omega) hd)
  have H := pratt_dyadic_two_step_local M (prattCutoffModulus Y) n h t
    (by unfold M; positivity) hn htL hT hSupp
  dsimp only
  change _≤(M:ℝ)*K
  exact H.trans_eq (by unfold K; ring)

#print axioms pratt_fixed_second_prime_index
#print axioms pratt_fixed_second_local_index
end
end Pratt
