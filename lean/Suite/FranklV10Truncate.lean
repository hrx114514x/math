import Suite.FranklV10Erasure
import Suite.FranklPivotEasy

namespace FranklV10Truncate
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
open scoped Classical
noncomputable section

def suffixX (x : ℕ → ℝ) (k j : ℕ) : ℝ := x (k+1+j)/x k
def suffixC (c : ℕ → ℝ) (k j : ℕ) : ℝ := c (k+1+j)
def truncateX (x : ℕ → ℝ) (k j : ℕ) := x (min j k)
def truncateC (c : ℕ → ℝ) (k j : ℕ) : ℝ := if j < k then c j else 0

theorem budget_suffix (x c : ℕ → ℝ) (k j : ℕ) (hc : c k=0) :
    budget (suffixX x k) (suffixC c k) j =
      (budget x c (k+1+j) - (budget x c k - x k))/(x k) := by
  unfold budget suffixX suffixC
  conv_rhs => arg 1; arg 1; arg 2; rw [sum_range_add,sum_range_succ]
  rw [hc,zero_mul,add_zero]
  simp only [mul_div_assoc, ← sum_div, sub_div, add_div]
  ring_nf
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem budget_truncate (x c : ℕ → ℝ) (k j : ℕ) :
    budget (truncateX x k) (truncateC c k) j = budget x c (min j k) := by
  unfold budget truncateX truncateC
  by_cases hj : j ≤ k
  · rw [min_eq_left hj]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [min_eq_left (by omega),if_pos (by omega)]
  · rw [min_eq_right (by omega)]
    congr 1
    let r := j-k
    have hr : j=k+r := by dsimp [r]; omega
    conv_lhs => rw [hr,sum_range_add]
    have h₁ : (∑ i ∈ range k, (if i < k then c i else 0) * x (min i k)) =
        ∑ i ∈ range k, c i * x i := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [if_pos h,min_eq_left h.le]
    have h₂ : (∑ i ∈ range r, (if k+i < k then c (k+i) else 0) * x (min (k+i) k)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [if_neg (by omega),zero_mul]
    rw [h₁,h₂,add_zero]

/-- The positive suffix is itself an admissible smaller normalized instance. -/
theorem suffix_feasible (n k : ℕ) (x c : ℕ → ℝ)
    (hk : k < n-1) (hx : ∀ j<n, 0 < x j) (ho : Antitone x)
    (hc : ∀ j<n-1, 0 ≤ c j ∧ c j ≤ 1)
    (hB : ∀ j<n, budget x c j ≤ 1)
    (ht : budget x c k=1) (hc0 : c k=0) :
    let r := n-(k+1)
    (∀ j<r, 0 < suffixX x k j) ∧ Antitone (suffixX x k) ∧
    (∀ j<r-1, 0 ≤ suffixC c k j ∧ suffixC c k j ≤ 1) ∧
    (∀ j<r, budget (suffixX x k) (suffixC c k) j ≤ 1) := by
  dsimp only
  have hp := hx k (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact div_pos (hx _ (by omega)) hp
  · intro i j hij
    exact div_le_div_of_nonneg_right (ho (show k+1+i ≤ k+1+j by omega)) hp.le
  · intro j hj
    exact hc _ (by omega)
  · intro j hj
    rw [budget_suffix _ _ _ _ hc0,ht]
    apply (div_le_one hp).mpr
    linarith [hB (k+1+j) (by omega)]

/-- Applying the lower-dimensional normalized inequality removes the tail
without lowering the actual objective, via the scaled harmonic prices. -/
theorem truncate_objective (n k : ℕ) (x c : ℕ → ℝ)
    (hk : k < n-1) (hx : ∀ j<n, 0 < x j)
    (hc : ∀ j<n-1, 0 ≤ c j ∧ c j ≤ 1) (hc0 : c k=0)
    (hsmall : objective (n-(k+1)) (suffixX x k) (suffixC c k) ≤ 0) :
    objective n x c ≤ objective n (truncateX x k) (truncateC c k) := by
  let r := n-(k+1)
  have hr : n=k+1+r := by dsimp [r]; omega
  have hr' : n-1=k+1+(r-1) := by dsimp [r]; omega
  have hp := hx k (by omega)
  have hrp : (0:ℝ)<r := by exact_mod_cast (show 0<r by dsimp [r]; omega)
  have hnp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : ∑ j ∈ range r, log (suffixX x k j) =
      (∑ j ∈ range r, log (x (k+1+j))) - (r:ℝ)*log (x k) := by
    have hconst : (∑ j ∈ range r, log (x k)) = (r:ℝ)*log (x k) := by
      simp [nsmul_eq_mul]
    rw [← hconst,← sum_sub_distrib]
    apply sum_congr rfl; intro j hj
    have hh := mem_range.mp hj
    rw [suffixX,log_div (hx _ (by omega)).ne' hp.ne']
  have hprice : (∑ j ∈ range (r-1), (n:ℝ)*charge n ((k+1+j:ℕ)+1) (c (k+1+j))) ≤
      ∑ j ∈ range (r-1), (r:ℝ)*charge r ((j:ℝ)+1) (suffixC c k j) := by
    apply sum_le_sum
    intro j hj
    have hh := mem_range.mp hj
    have hc' := (hc (k+1+j) (by omega)).1
    have hki : ((k+1:ℕ):ℝ) < (((k+1+j:ℕ):ℝ)+1) := by
      exact_mod_cast (show k+1<k+1+j+1 by omega)
    have him : (((k+1+j:ℕ):ℝ)+1)+1 ≤ n := by
      exact_mod_cast (show k+1+j+1+1 ≤ n by omega)
    have hh' := suffix_charge_scale (show (0:ℝ) ≤ (k+1:ℕ) by positivity) hki him hc'
    have h₁ : (n:ℝ)-((k+1:ℕ):ℝ) = (r:ℝ) := by
      have e : (n:ℝ) = ((k+1:ℕ):ℝ)+(r:ℝ) := by exact_mod_cast hr
      linarith
    have h₂ : ((k+1+j:ℕ):ℝ)+1-((k+1:ℕ):ℝ) = (j:ℝ)+1 := by
      push_cast
      ring
    rw [h₁,h₂] at hh'
    exact hh'
  rw [← mul_sum,← mul_sum] at hprice
  have htail : (∑ j ∈ range r, log (x (k+1+j))) +
      (n:ℝ)*(∑ j ∈ range (r-1), charge n ((k+1+j:ℕ)+1) (c (k+1+j))) ≤
      (r:ℝ)*log (x k) := by
    have hs := mul_le_mul_of_nonneg_left hsmall hrp.le
    change (r:ℝ)*((∑ j ∈ range r, log (suffixX x k j))/(r:ℝ) + _) ≤ _ at hs
    rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ hrp.ne',mul_zero,hlog] at hs
    linarith
  have hL : (∑ j ∈ range n, log (truncateX x k j)) =
      (∑ j ∈ range (k+1), log (x j)) + (r:ℝ)*log (x k) := by
    rw [hr,sum_range_add]
    have h₁ : (∑ i ∈ range (k+1), log (truncateX x k i)) =
        ∑ i ∈ range (k+1), log (x i) := by
      apply sum_congr rfl; intro j hj
      have hh := mem_range.mp hj
      rw [truncateX,min_eq_left (by omega)]
    have h₂ : (∑ i ∈ range r, log (truncateX x k (k+1+i))) = (r:ℝ)*log (x k) := by
      have hkk (i : ℕ) : k ≤ k+1+i := by omega
      simp [truncateX, min_eq_right (hkk _), nsmul_eq_mul]
    rw [h₁,h₂]
  have hC (m : ℕ) (hm : k ≤ m) :
      (∑ j ∈ range m, charge n ((j:ℝ)+1) (truncateC c k j)) =
        ∑ j ∈ range k, charge n ((j:ℝ)+1) (c j) := by
    let t:=m-k
    have ht : m=k+t := by dsimp [t]; omega
    conv_lhs => rw [ht,sum_range_add]
    have hh : (∑ j ∈ range k, charge n ((j:ℝ)+1) (truncateC c k j)) =
        ∑ j ∈ range k, charge n ((j:ℝ)+1) (c j) := by
      apply sum_congr rfl; intro j hj
      rw [truncateC,if_pos (mem_range.mp hj)]
    have hz : (∑ j ∈ range t, charge n (((k+j:ℕ):ℝ)+1) (truncateC c k (k+j)))=0 := by
      apply sum_eq_zero; intro j hj
      simp [truncateC,charge,show ¬ k+j<k by omega]
    rw [hh,hz,add_zero]
  unfold objective
  rw [hL,hC _ (by omega)]
  apply (le_of_mul_le_mul_left ?_ hnp)
  rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ hnp.ne',
    mul_div_cancel_left₀ _ hnp.ne']
  conv_lhs => arg 1; rw [hr,sum_range_add]
  conv_lhs => arg 2; arg 2; rw [hr',sum_range_add,sum_range_succ,hc0]
  have hz : charge (↑n) (↑k + 1) 0 = 0 := by simp [charge]
  rw [hz,add_zero]
  linarith
end
end FranklV10Truncate
#print axioms FranklV10Truncate.suffix_feasible
#print axioms FranklV10Truncate.truncate_objective
