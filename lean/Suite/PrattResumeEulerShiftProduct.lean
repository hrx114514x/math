import Suite.PrattResumeEulerShift
import Suite.PrattResumePrimeLogReciprocal

namespace Pratt
open scoped BigOperators
noncomputable section

/-- The sharp logarithmic prefix estimate reduces to an ordinary convergent
    shifted Euler product; no asymptotic estimate about the primes enters
    this comparison. Taking ε=1/log N gives the absolute factor exp 8. -/
theorem pratt_euler_shift_product (S : Finset ℕ) (N : ℕ) (hN : 2≤N)
    (hS : ∀ p∈S,p.Prime ∧ p≤N)
    (ε : ℝ) (hε : 0≤ε) :
    (∏ p ∈ S,(1-(p:ℝ)^(-1-ε))) ≤
      (∏ p ∈ S,(1-1/(p:ℝ)))*Real.exp (8*ε*Real.log (N:ℝ)) := by
  let A (p : ℕ) : ℝ := 1-(p:ℝ)^(-1-ε)
  let B (p : ℕ) : ℝ := 1-1/(p:ℝ)
  have hP (p : ℕ) (hp : p ∈ S) : (2:ℝ)≤p := by exact_mod_cast (hS p hp).1.two_le
  have hA (p : ℕ) (hp : p ∈ S) : 0<A p := by
    unfold A
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      ((by norm_num : (1:ℝ)<2).trans_le (hP p hp)) (by linarith))
  have hB (p : ℕ) (hp : p ∈ S) : 0<B p := by
    unfold B
    apply sub_pos.mpr
    apply (div_lt_iff₀ ((by norm_num : (0:ℝ)<2).trans_le (hP p hp))).mpr
    linarith [hP p hp]
  have hC (p : ℕ) (hp : p ∈ S) : 0<A p/B p := div_pos (hA p hp) (hB p hp)
  have H :
      Real.log (∏ p ∈ S,A p/B p)≤8*ε*Real.log (N:ℝ) := by
    rw [Real.log_prod _ _ (fun p hp=>(hC p hp).ne')]
    calc
      _ ≤ ∑ p ∈ S,2*ε*(Real.log (p:ℝ)/(p:ℝ)) :=
        Finset.sum_le_sum (fun p hp => pratt_euler_shift_factor p ε (hP p hp) hε)
      _ = (2*ε)*(∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2*ε)*(4*Real.log (N:ℝ)) := mul_le_mul_of_nonneg_left
        (pratt_prime_log_reciprocal S N hN hS) (by positivity)
      _ = _ := by ring
  have HP := Real.exp_le_exp.mpr H
  rw [Real.exp_log (Finset.prod_pos hC),Finset.prod_div_distrib] at HP
  exact (div_le_iff₀ (Finset.prod_pos hB)).mp HP |>.trans_eq (mul_comm _ _)

#print axioms pratt_euler_shift_product
end
end Pratt
