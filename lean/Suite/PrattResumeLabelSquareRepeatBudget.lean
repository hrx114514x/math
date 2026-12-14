import Suite.PrattResumeLastException
import Suite.PrattResumeCarmichaelExceptionalCount
import Suite.PrattResumeCarmichaelSelectedPower
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Repeated band primes in the cofactor, with no prime-distribution
    assumption. True divisors d need not be coprime to the band primes. -/
theorem pratt_marked_square_repeat_budget (X Y Z : ℕ) (hY : 2≤Y)
    (D : Finset ℕ) (hD : ∀ d∈D,0<d ∧ d≤X) (W : ℕ→ℕ→ℝ) (A : ℝ) (hA : 0≤A)
    (hW : ∀ d∈D,∀ m,|W d m|≤A) :
    ∑ d∈D,∑ m∈((Finset.Icc Y Z).biUnion
      (fun r=>(Finset.Icc 1 (X/d)).filter (fun m=>r^2∣m))),|W d m| ≤
      A*(X:ℝ)*(1+Real.log (X:ℝ))/((Y:ℝ)-1) := by
  classical
  let Q := Finset.Icc Y Z
  let S (d r : ℕ) := (Finset.Icc 1 (X/d)).filter (fun m=>r^2∣m)
  have hYe : 0<(Y:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<Y by omega))
  have hQ := pratt_reciprocal_square_interval Y Z hY
  have hBound (d : ℕ) (hd : d∈D) :
      ∑ m∈Q.biUnion (S d),|W d m|≤A*(X:ℝ)*(1/(d:ℝ))*(1/((Y:ℝ)-1)) := by
    calc
      _ ≤ ∑ r∈Q,∑ m∈S d r,|W d m| :=
        pratt_biUnion_nonneg_sum _ _ _ (fun _=>abs_nonneg _)
      _ ≤ ∑ r∈Q, A*(X:ℝ)*(1/(d:ℝ))*(1/(r:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro r hr
        have hR : 0<r := (by omega : 0<Y).trans_le (Finset.mem_Icc.mp hr).1
        have H := pratt_card_positive_multiples_le (X/d) (r^2) (pow_pos hR _)
        have HS : ((S d r).card:ℝ)≤(X:ℝ)/(d:ℝ)/(r:ℝ)^2 :=
          H.trans (by
            rw [Nat.cast_pow]
            exact div_le_div_of_nonneg_right (Nat.cast_div_le : ((X/d:ℕ):ℝ)≤(X:ℝ)/d) (by positivity))
        calc
          _ ≤ ∑ _∈S d r,A := Finset.sum_le_sum (fun m _=>hW d hd m)
          _ = A*((S d r).card:ℝ) := by simp [mul_comm]
          _ ≤ A*((X:ℝ)/(d:ℝ)/(r:ℝ)^2) := mul_le_mul_of_nonneg_left HS hA
          _ = _ := by ring
      _ = A*(X:ℝ)*(1/(d:ℝ))*(∑ r∈Q,1/(r:ℝ)^2) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  have HH := pratt_harmonic_multipliers_le_log D X 1 (by norm_num) hD
  rw [one_mul] at HH
  calc
    _ ≤ ∑ d∈D,A*(X:ℝ)*(1/(d:ℝ))*(1/((Y:ℝ)-1)) :=
      Finset.sum_le_sum hBound
    _ = (A*(X:ℝ)*(1/((Y:ℝ)-1)))*(∑ d∈D,1/(d:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ (A*(X:ℝ)*(1/((Y:ℝ)-1)))*(1+Real.log (X:ℝ)) := mul_le_mul_of_nonneg_left HH (by positivity)
    _ = _ := by ring

#print axioms pratt_marked_square_repeat_budget
end
end Pratt
