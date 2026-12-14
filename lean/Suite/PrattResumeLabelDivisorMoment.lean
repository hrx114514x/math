import Suite.PrattResumeCarmichaelExceptionalCount

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattDivisibilityWeight {ι : Type*} (I : Finset ι) (D : ι→ℕ) (W : ι→ℝ) (n : ℕ) : ℝ :=
  ∑ i∈I, if D i∣n then W i else 0

/-- Exact finite second-moment inequality for the repeated-prime loss,
    before summing the prime-power majorants. Coincident primes and
    different primes use the actual least common multiple. -/
theorem pratt_divisibility_second_moment {ι : Type*} (I : Finset ι)
    (D : ι→ℕ) (W : ι→ℝ) (X : ℕ)
    (hD : ∀ i∈I,0<D i) (hW : ∀ i∈I,0≤W i) :
    ∑ n∈Finset.Icc 1 X,(prattDivisibilityWeight I D W n)^2≤
      (X:ℝ)*(∑ i∈I,∑ j∈I,W i*W j/((D i).lcm (D j):ℝ)) := by
  classical
  let N := Finset.Icc 1 X
  let L (i j : ι) := (D i).lcm (D j)
  have HE (n : ℕ) :
     (prattDivisibilityWeight I D W n)^2 =
       ∑ i∈I,∑ j∈I,if L i j∣n then W i*W j else 0 := by
    unfold prattDivisibilityWeight
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have HT : L i j∣n ↔ D i∣n ∧ D j∣n := Nat.lcm_dvd_iff
    by_cases hI : D i∣n <;> by_cases hJ : D j∣n <;> simp [hI,hJ,HT]
  calc
    _ = ∑ i∈I,∑ j∈I,∑ n∈N,if L i j∣n then W i*W j else 0 := by
      simp only [HE]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ ≤ ∑ i∈I,∑ j∈I,(X:ℝ)*(W i*W j/(L i j:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hL : 0<L i j := Nat.lcm_pos (hD i hi) (hD j hj)
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (pratt_card_positive_multiples_le X (L i j) hL)
        (mul_nonneg (hW i hi) (hW j hj))).trans_eq (by ring)
    _ = _ := by simp only [Finset.mul_sum]; rfl

#print axioms pratt_divisibility_second_moment
end
end Pratt
