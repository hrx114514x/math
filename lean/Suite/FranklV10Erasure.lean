import Suite.FranklScalarNoLocalMax
namespace FranklV10Erasure
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
open scoped Classical
noncomputable section

def eraseWeights (x c : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if k < j then x j / (1 - c k) else x j

theorem budget_erase_after (x c : ℕ → ℝ) (k j : ℕ) (hkj : k < j) :
    budget (eraseWeights x c k) (Function.update c k 0) j =
      (budget x c k - x k) +
        (budget x c j - (budget x c k - x k) - c k * x k)/(1 - c k) := by
  let r := j - (k+1)
  have hj : j = (k+1)+r := by dsimp [r]; omega
  have hs (l : ℕ) (hl : l ∈ range r) :
      Function.update c k 0 ((k+1)+l) * eraseWeights x c k ((k+1)+l) =
        (c ((k+1)+l) * x ((k+1)+l))/(1-c k) := by
    rw [Function.update_of_ne (by omega),eraseWeights,if_pos (by omega),mul_div_assoc]
  have hp (l : ℕ) (hl : l ∈ range k) :
      Function.update c k 0 l * eraseWeights x c k l = c l * x l := by
    have h := mem_range.mp hl
    rw [Function.update_of_ne (by omega),eraseWeights,if_neg (by omega)]
  unfold budget
  rw [show eraseWeights x c k j = x j/(1-c k) by simp [eraseWeights,hkj]]
  conv_lhs => arg 2; rw [hj,sum_range_add,sum_range_succ]
  conv_rhs => arg 2; arg 1; arg 1; arg 1; arg 2; rw [hj,sum_range_add,sum_range_succ]
  rw [sum_congr rfl hp, sum_congr rfl hs, ← sum_div, Function.update_self, zero_mul, add_zero]
  simp only [sub_div, add_div]
  ring

theorem budget_erase_before (x c : ℕ → ℝ) (k j : ℕ) (hjk : j ≤ k) :
    budget (eraseWeights x c k) (Function.update c k 0) j = budget x c j := by
  unfold budget
  rw [eraseWeights,if_neg (by omega)]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [eraseWeights, if_neg (by omega), Function.update_of_ne (by omega)]

theorem erase_feasible (n k : ℕ) (x c : ℕ → ℝ)
    (hk : k<n-1) (hx : ∀ j < n, 0 < x j) (ho : Antitone x)
    (hc : ∀ j < n-1, 0 ≤ c j ∧ c j ≤ 1) (hB : ∀ j < n, budget x c j ≤ 1)
    (ht : budget x c k=1) :
    c k < 1 ∧ (∀ j<n, 0 < eraseWeights x c k j) ∧ Antitone (eraseWeights x c k) ∧
      (∀ j<n-1, 0 ≤ Function.update c k 0 j ∧ Function.update c k 0 j ≤ 1) ∧
      (∀ j<n, budget (eraseWeights x c k) (Function.update c k 0) j ≤ 1) := by
  have hs : x (k+1) ≤ (1-c k)*x k := by
    have h := hB (k+1) (by omega)
    unfold budget at h ht
    rw [sum_range_succ] at h
    linarith
  have hd : 0 < 1 - c k := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h (hx k (by omega)).le).trans'
      hs)) (hx (k+1) (by omega))
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · intro j hj
    unfold eraseWeights
    split_ifs
    · exact div_pos (hx j hj) hd
    · exact hx j hj
  · intro i j hij
    unfold eraseWeights
    by_cases hi : k < i
    · rw [if_pos hi,if_pos (by omega)]
      exact div_le_div_of_nonneg_right (ho hij) hd.le
    · rw [if_neg hi]
      by_cases hj : k < j
      · rw [if_pos hj]
        apply (div_le_iff₀ hd).mpr
        have h₁ := (ho (show k+1 ≤ j by omega)).trans hs
        have h₂ := mul_le_mul_of_nonneg_left (ho (show i ≤ k by omega)) hd.le
        linarith
      · rw [if_neg hj]; exact ho hij
  · intro j hj
    by_cases h : j=k
    · subst j; simp
    · rw [Function.update_of_ne h]; exact hc j hj
  · intro j hj
    by_cases h : k < j
    · rw [budget_erase_after _ _ _ _ h,ht]
      have hb := hB j hj
      have h' : (budget x c j -(1-x k)-c k*x k)/(1-c k) ≤ x k := by
        apply (div_le_iff₀ hd).mpr; linarith
      linarith
    · rw [budget_erase_before _ _ _ _ (by omega)]; exact hB j hj

theorem erase_objective (n k : ℕ) (x c : ℕ → ℝ) (hk : k<n-1)
    (hx : ∀ j < n, 0 < x j) (hc : c k < 1) :
    objective n x c ≤ objective n (eraseWeights x c k) (Function.update c k 0) := by
  let r := n-(k+1)
  have hr : n = k+1+r := by dsimp [r]; omega
  have hd : 0 < 1-c k := sub_pos.mpr hc
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hL : (∑ j ∈ range n, log (eraseWeights x c k j)) =
      (∑ j ∈ range n, log (x j)) - (r:ℝ)*log (1-c k) := by
    have hp : (∑ j ∈ range (k+1), log (eraseWeights x c k j)) =
        ∑ j ∈ range (k+1), log (x j) := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [eraseWeights,if_neg (by omega)]
    have hq : (∑ j ∈ range r, log (eraseWeights x c k ((k+1)+j))) =
        ∑ j ∈ range r, (log (x ((k+1)+j)) - log (1-c k)) := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [eraseWeights,if_pos (by omega),log_div (hx _ (by omega)).ne' hd.ne']
    conv_lhs => rw [hr,sum_range_add]
    conv_rhs => arg 1; rw [hr,sum_range_add]
    rw [hp,hq,sum_sub_distrib]
    simp [nsmul_eq_mul]
    ring
  have hc0 : charge n ((k:ℝ)+1) 0 = 0 := by simp [charge]
  have hC : (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (Function.update c k 0 j)) =
      (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (c j)) - charge n ((k:ℝ)+1) (c k) := by
    have hm : k ∈ range (n-1) := mem_range.mpr hk
    rw [← (range (n-1)).sum_erase_add (fun j => charge n ((j:ℝ)+1) (Function.update c k 0 j)) hm,
      ← (range (n-1)).sum_erase_add (fun j => charge n ((j:ℝ)+1) (c j)) hm, Function.update_self,hc0]
    have he := sum_congr (rfl : (range (n-1)).erase k = (range (n-1)).erase k)
      (fun j hj => congrArg (charge n ((j:ℝ)+1))
        (Function.update_of_ne (ne_of_mem_erase hj) 0 c))
    rw [he]
    ring
  have hp : charge n ((k:ℝ)+1) (c k) ≤ ((r:ℝ)/n)*(-log (1-c k)) := by
    have ha : (r:ℝ) = (n:ℝ)-((k:ℝ)+1) := by
      have e : (n:ℝ) = (k:ℝ)+1+(r:ℝ) := by exact_mod_cast hr
      linarith
    rw [ha,charge,if_neg hc.ne]
    exact min_le_right _ _
  unfold objective
  rw [hL,hC]
  have hrew (A L : ℝ) : (A-(r:ℝ)*L)/(n:ℝ) =
      A/(n:ℝ) + ((r:ℝ)/n)*(-L) := by ring
  rw [hrew]
  linarith
end
end FranklV10Erasure
#print axioms FranklV10Erasure.erase_feasible
#print axioms FranklV10Erasure.erase_objective
