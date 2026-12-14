import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Scalar parts of the local-transversal proof and the tied-client bound
in partite.tex. These do not assume a hypergraph theorem and do not prove
the remaining vector possibility, component accounting, or capacity lifting. -/
namespace LeanSuite.PartiteArithmetic
set_option maxHeartbeats 0

theorem one_low_norm_minimum (a b s : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    -(max (a-b) 0)^2 ≤ a^2*(s-1)+b^2*(1/s-1) := by
  by_cases hab : a ≤ b
  · rw [max_eq_right (sub_nonpos.mpr hab)]
    have hsq : a^2 ≤ b^2 := pow_le_pow_left₀ ha hab 2
    have hsa : s*a^2 ≤ b^2 :=
      (mul_le_of_le_one_left (sq_nonneg a) hs₁).trans hsq
    have hd : 0 ≤ b^2/s-a^2 := by
      rw [sub_nonneg]
      apply (le_div_iff₀ hs).mpr
      simpa [mul_comm] using hsa
    have hprod := mul_nonneg (sub_nonneg.mpr hs₁) hd
    calc
      _ = 0 := by norm_num
      _ ≤ (1-s)*(b^2/s-a^2) := hprod
      _ = _ := by field_simp; ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hab))]
    have h := div_nonneg (sq_nonneg (a*s-b)) hs.le
    calc
      _ ≤ -(a-b)^2+(a*s-b)^2/s := le_add_of_nonneg_right h
      _ = _ := by field_simp; ring

/-- Conclusion of the four-transversal clique bound from the inequalities
obtained by counting the four disjoint transversals and using capacities. -/
theorem four_transversal_scalar
    (Y G d : ℝ) (_hy : 0 ≤ Y) (hd : 0 ≤ d) (hg : G ≤ Y/3)
    (hlo : Y^2-Y ≤ G-d)
    (hraw : 3*(G-d) ≤ Y*(1-Y)+4*(max (2/3-Y) 0)^2) :
    Y ≤ 1 ∧ G-d ≤ (1-Y)/3 := by
  have hy₁ : Y≤1 := by
    by_contra hh
    have hgt := lt_of_not_ge hh
    have hr : max (2/3-Y) 0 = 0 := max_eq_right (by linarith)
    rw [hr] at hraw
    nlinarith [mul_pos (show 0 < Y-1 by linarith) (show 0 < Y by linarith)]
  refine ⟨hy₁,?_⟩
  by_cases hy₂ : Y ≤ 1/2
  · linarith
  · have hnon : 0 ≤ 2 * max (2/3-Y) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hcap : 2*max (2/3-Y) 0 ≤ 1-Y := by
      have hm : max (2/3-Y) 0 ≤ (1-Y)/2 := by
        apply max_le <;> linarith
      linarith
    have hsq := pow_le_pow_left₀ hnon hcap 2
    nlinarith only [hraw,hsq]

theorem tied_rank_at_least_five (i : ℝ) (hi : 5 ≤ i) :
    (1/3+1/(i-1))*i/(i+1) ≤ 1/2 := by
  have h₁ : 0 < i-1 := by linarith
  have h₂ : 0 < i+1 := by linarith
  apply (div_le_iff₀ h₂).2
  have he : (1/3+1/(i-1))*i = ((i+2)*i)/(3*(i-1)) := by
    field_simp [h₁.ne'] <;> ring <;> simp
  rw [he]
  apply (div_le_iff₀ (mul_pos (by norm_num) h₁)).2
  nlinarith [mul_nonneg (show 0 ≤ i-5 by linarith) (show 0 ≤ i+1 by linarith)]

#print axioms one_low_norm_minimum
#print axioms four_transversal_scalar
#print axioms tied_rank_at_least_five
end LeanSuite.PartiteArithmetic
