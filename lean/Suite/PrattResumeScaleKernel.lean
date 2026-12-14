import Suite.PrattV14ScaleVariation
import Suite.PrattV14LargeLinksSummable

namespace Pratt
open scoped BigOperators
noncomputable section

private theorem geom_subset_bound (S : Finset ℕ) (r : ℝ) (hr : 0≤r) (hr1 : r<1) :
    (∑ i ∈ S,r^i) ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum S (fun _ _ => pow_nonneg hr _)

def scaleJump (i j : ℕ) : ℕ := (i-j)+(j-i)

/-- The scale-difference kernel has bounded row mass even when the
    admissible index family varies arbitrarily with the starting scale. -/
theorem scaleJump_row_bound (S : Finset ℕ) (r : ℝ) (hr : 0≤r) (hr1 : r<1) (i : ℕ) :
    (∑ j ∈ S,r^scaleJump i j) ≤ 2/(1-r) := by
  classical
  let A := S.filter (fun j => i≤j)
  let B := S.filter (fun j => ¬i≤j)
  have hA : Set.InjOn (fun j : ℕ => j-i) (A : Set ℕ) := by
    intro j hj k hk H
    have Hj := (Finset.mem_filter.mp hj).2
    have Hk := (Finset.mem_filter.mp hk).2
    change j-i=k-i at H
    omega
  have hB : Set.InjOn (fun j : ℕ => i-j) (B : Set ℕ) := by
    intro j hj k hk H
    have Hj := (Finset.mem_filter.mp hj).2
    have Hk := (Finset.mem_filter.mp hk).2
    change i-j=i-k at H
    omega
  have H₁ : (∑ j ∈ A,r^scaleJump i j)≤(1-r)⁻¹ := by
    calc
      _ = ∑ j ∈ A,r^(j-i) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [scaleJump,Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hj).2]
      _ = ∑ j ∈ A.image (fun j=>j-i),r^j := (Finset.sum_image hA).symm
      _ ≤ _ := geom_subset_bound _ r hr hr1
  have H₂ : (∑ j ∈ B,r^scaleJump i j)≤(1-r)⁻¹ := by
    calc
      _ = ∑ j ∈ B,r^(i-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [scaleJump,Nat.sub_eq_zero_of_le (le_of_not_ge (Finset.mem_filter.mp hj).2)]
      _ = ∑ j ∈ B.image (fun j=>i-j),r^j := (Finset.sum_image hB).symm
      _ ≤ _ := geom_subset_bound _ r hr hr1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => i≤j)]
  rw [div_eq_mul_inv]
  linarith only [H₁,H₂]

def scaleWalkMass (S : ℕ → Finset ℕ) (r : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, i => ∑ j ∈ S i,r^scaleJump i j*scaleWalkMass S r n j

/-- Sum the variation kernel over all paths of precisely n prescribed
    transitions, including every possible intermediate index. -/
theorem scaleWalkMass_le (S : ℕ → Finset ℕ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (n i : ℕ) :
    scaleWalkMass S r n i ≤ (2/(1-r))^n := by
  induction n generalizing i with
  | zero => simp [scaleWalkMass]
  | succ n ih =>
      rw [scaleWalkMass,pow_succ,mul_comm]
      calc
        _ ≤ ∑ j ∈ S i,r^scaleJump i j*(2/(1-r))^n :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (pow_nonneg hr _))
        _ = (∑ j ∈ S i,r^scaleJump i j)*(2/(1-r))^n := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (scaleJump_row_bound _ r hr hr1 i)
          (by exact pow_nonneg (div_nonneg (by norm_num) (by linarith)) _)

#print axioms scaleJump_row_bound
#print axioms scaleWalkMass_le
end
end Pratt
