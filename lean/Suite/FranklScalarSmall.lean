import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace FranklScalarSmall
open Finset Real

/-- If the first coefficient is small enough for the remaining number of rows,
negative-log loss can be paid directly by a weighted log inequality. -/
theorem log_first_tail (a : ℕ) {M x c : ℝ} (hx : 0 < x) (hM : x ≤ M)
    (hc : 0 ≤ c) (hc' : c < 1) (hsmall : ((a:ℝ)+1)*c ≤ 1) :
    log x + (a:ℝ)*log (M-c*x) + (a:ℝ)*(-log (1-c)) ≤
      ((a:ℝ)+1)*log M := by
  have hM' : 0 < M := hx.trans_le hM
  have hA : 0 < (a:ℝ)+1 := by positivity
  have hC : 0 < 1-c := by linarith
  have hx' : 0 < M-c*x := by
    have hh := mul_pos hC hx
    nlinarith
  let y := (M-c*x)/(1-c)
  have hy : 0 < y := div_pos hx' hC
  have hsum : 1/((a:ℝ)+1)+(a:ℝ)/((a:ℝ)+1)=1 := by
    field_simp <;> ring
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show y ∈ Set.Ioi (0:ℝ) from hy)
    (div_nonneg zero_le_one hA.le) (div_nonneg (by positivity) hA.le) hsum
  simp only [smul_eq_mul] at hj
  have ht :
      ((a:ℝ)+1)*M - (x+(a:ℝ)*y) =
        ((M-x)*(1-((a:ℝ)+1)*c))/(1-c) := by
    dsimp [y]
    field_simp <;> ring
  have hsum_le : (1/((a:ℝ)+1))*x + ((a:ℝ)/((a:ℝ)+1))*y ≤ M := by
    have hr : 0 ≤ ((a:ℝ)+1)*M - (x+(a:ℝ)*y) := by
      rw [ht]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hsmall)) hC.le
    have hEq : (1/((a:ℝ)+1))*x + ((a:ℝ)/((a:ℝ)+1))*y =
        (x+(a:ℝ)*y)/((a:ℝ)+1) := by field_simp
    rw [hEq]
    exact (div_le_iff₀ hA).mpr (by linarith)
  have hl := hj.trans (Real.log_le_log (by positivity) hsum_le)
  have hres := mul_le_mul_of_nonneg_left hl hA.le
  have hEq : ((a:ℝ)+1)*(1/((a:ℝ)+1)*log x + ((a:ℝ)/((a:ℝ)+1))*log y) =
      log x + (a:ℝ)*log y := by field_simp
  rw [hEq, show log y = log (M-c*x) - log (1-c) from log_div hx'.ne' hC.ne'] at hres
  linarith

/-- Full arbitrary-row scalar theorem in the regime where each coefficient
c_i is at most the reciprocal of the number of rows from i onward.
No order hypothesis on x is needed in this small-coefficient regime. The
logarithmic branch itself is paid, hence so is its minimum with the
linear branch in exact.md Lemma 2. -/
theorem all_small_prefix_scalar (m : ℕ) (x c : ℕ → ℝ) (M : ℝ)
    (hx : ∀ j < m, 0 < x j)
    (hc : ∀ j < m, 0 ≤ c j ∧ c j < 1 ∧ ((m-j:ℕ):ℝ)*c j ≤ 1)
    (hbudget : ∀ j < m, x j + ∑ i ∈ range j, c i*x i ≤ M) :
    (∑ i ∈ range m, log (x i)) +
      (∑ i ∈ range m, ((m-1-i:ℕ):ℝ) * (-log (1-c i))) ≤ (m:ℝ) * log M := by
  induction m generalizing x c M with
  | zero => simp
  | succ m ih =>
    have hz : 0 < m+1 := Nat.zero_lt_succ _
    have hx0 := hx 0 hz
    obtain ⟨hc0,hc0',hcs⟩ := hc 0 hz
    have hM : x 0 ≤ M := by simpa using hbudget 0 hz
    have hcs' : ((m:ℝ)+1)*c 0 ≤ 1 := by simpa using hcs
    have hpay := log_first_tail m hx0 hM hc0 hc0' hcs'
    have hnext := ih (fun j => x (j+1)) (fun j => c (j+1)) (M-c 0*x 0)
      (fun j hj => hx (j+1) (Nat.succ_lt_succ hj)) (by
        intro j hj
        obtain ⟨hcn,hcn',hcn''⟩ := hc (j+1) (Nat.succ_lt_succ hj)
        exact ⟨hcn,hcn',by simpa using hcn''⟩) (by
        intro j hj
        have hb := hbudget (j+1) (Nat.succ_lt_succ hj)
        rw [sum_range_succ'] at hb
        dsimp at hb ⊢
        linarith)
    rw [sum_range_succ',sum_range_succ']
    simp only [Nat.cast_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hh : (∑ i ∈ range m, ↑(m-(i+1)) * -log (1-c (i+1))) =
        ∑ i ∈ range m, ((m-1-i:ℕ):ℝ) * -log (1-c (i+1)) := by
      apply sum_congr rfl
      intro i hi
      rw [show m-(i+1) = m-1-i by omega]
    rw [hh]
    linarith

end FranklScalarSmall

#print axioms FranklScalarSmall.all_small_prefix_scalar
