import Suite.PrattResumeMultiplierScaleBounds

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_multiplier_index_disjoint :
    ∀ i j : ℕ,i≠j→Disjoint (prattMultiplierIndex i) (prattMultiplierIndex j) := by
  intro i j h
  apply Finset.disjoint_left.mpr
  intro m hi hj
  have Hi := Finset.mem_Ico.mp hi
  have Hj := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with H|H
  · have H₁ : i+1≤j := H
    have H₂ : (2:ℕ)^(i+1)≤2^j := pow_le_pow_right' (by decide : 1≤(2:ℕ)) H₁
    have H₃ : (2:ℕ)^(2^(i+1):ℕ)≤2^(2^j:ℕ) := pow_le_pow_right' (by decide : 1≤(2:ℕ)) H₂
    exact (not_lt_of_ge (H₃.trans Hj.1)) Hi.2
  · have H₁ : j+1 ≤ i := H
    have H₂ : (2:ℕ)^(j+1)≤2^i := pow_le_pow_right' (by decide : 1≤(2:ℕ)) H₁
    have H₃ : (2:ℕ)^(2^(j+1):ℕ)≤2^(2^i:ℕ) := pow_le_pow_right' (by decide : 1≤(2:ℕ)) H₂
    exact (not_lt_of_ge (H₃.trans Hi.1)) Hj.2

/-- The scales in an arbitrary finite union of dyadic multiplier indices
    sum to at most twice their common upper cap. -/
theorem pratt_scale_sum_le_twice (I : Finset ℕ) (T : ℝ) (hT : 0≤T)
    (hI : ∀ i∈I, prattScale i≤T) :
    (∑ i∈I,prattScale i)≤2*T := by
  classical
  by_cases h : I.Nonempty
  · let n := I.max' h
    have hn : n∈I := Finset.max'_mem _ _
    have hSub : I⊆Finset.range (n+1) :=
      fun i hi=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I i hi))
    have HP : (∑ i∈Finset.range (n+1),(2:ℝ)^i) = 2^(n+1)-1 := by
      have H := geom_sum_mul (2:ℝ) (n+1)
      norm_num at H ⊢
      exact H
    calc
      _ ≤ ∑ i∈Finset.range (n+1),prattScale i :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => (prattScale_pos i).le)
      _ = (∑ i∈Finset.range (n+1),(2:ℝ)^i)*Real.log 2 := by
        unfold prattScale
        rw [Finset.sum_mul]
      _ ≤ ((2:ℝ)^(n+1))*Real.log 2 := by
        rw [HP]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Real.log_nonneg (by norm_num))
      _ = 2*prattScale n := by unfold prattScale; rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hI n hn) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    positivity

#print axioms pratt_multiplier_index_disjoint
#print axioms pratt_scale_sum_le_twice
end
end Pratt
