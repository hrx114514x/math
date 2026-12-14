import Suite.FranklV10ExceptionalGap
import Mathlib.Algebra.GeomSum

namespace FranklV10TerminalProduct
open Finset Real
open scoped Classical
noncomputable section

/-- Bernoulli/geometric-sum form of the terminal product argument.
It avoids differentiating at a zero endpoint. -/
theorem terminal_polynomial (r : ℕ) (S A : ℝ)
    (hs : 0 ≤ S) (hs' : S ≤ 1) (hA : 0 ≤ A) (hAr : 1-A ≤ (r:ℝ)*A) :
    S^r * (1-S+A*S) ≤ A := by
  have hsum : (r:ℝ)*S^r ≤ ∑ i ∈ range r, S^i := by
    calc
      _ = ∑ _ ∈ range r, S^r := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro i hi
        have he : r=i+(r-i) := by have hh := mem_range.mp hi; omega
        conv_lhs => rw [he,pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hs _) (pow_le_one₀ hs hs')
  have hgeom := geom_sum_mul_neg S r
  have h₁ := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hs')
  have h₂ := mul_le_mul_of_nonneg_left (show (r:ℝ)*S^r*(1-S) ≤ 1-S^r by
    linarith) hA
  have h₃ := mul_le_mul_of_nonneg_right hAr
    (mul_nonneg (pow_nonneg hs r) (sub_nonneg.mpr hs'))
  calc
    _ = A*S^r+(1-A)*(S^r*(1-S)) := by ring
    _ ≤ A*S^r+((r:ℝ)*A)*(S^r*(1-S)) := add_le_add_left h₃ _
    _ = A*S^r+A*((r:ℝ)*S^r*(1-S)) := by ring
    _ ≤ A := by linarith

theorem arith_geom_rows (r : ℕ) (y : ℕ → ℝ) (hr : 0<r) (hy : ∀ i<r, 0<y i) :
    ∏ i ∈ range r, y i ≤ ((∑ i ∈ range r, y i)/(r:ℝ))^r := by
  let S := ∑ i ∈ range r, y i
  let A := S/(r:ℝ)
  have hp : (0:ℝ)<r := by exact_mod_cast hr
  have hS : 0<S := sum_pos (fun i hi => hy i (mem_range.mp hi)) ⟨0,mem_range.mpr hr⟩
  have hA : 0<A := div_pos hS hp
  have hsum : (∑ i ∈ range r, log (y i/A)) ≤ 0 := by
    calc
      _ ≤ ∑ i ∈ range r, (y i/A - 1) := by
        apply sum_le_sum; intro i hi
        exact log_le_sub_one_of_pos (div_pos (hy i (mem_range.mp hi)) hA)
      _ = 0 := by
        rw [sum_sub_distrib,← sum_div]
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
        change S/A-(r:ℝ)=0
        dsimp [A]
        field_simp
  have hlog : (∑ i ∈ range r, log (y i/A)) =
      (∑ i ∈ range r, log (y i)) - (r:ℝ)*log A := by
    calc
      _ = ∑ i ∈ range r, (log (y i) - log A) := by
        apply sum_congr rfl; intro i hi
        exact log_div (hy i (mem_range.mp hi)).ne' hA.ne'
      _ = _ := by rw [sum_sub_distrib]; simp [nsmul_eq_mul]
  rw [hlog,← log_prod _ _ (fun i hi => (hy i (mem_range.mp hi)).ne'),← log_pow] at hsum
  have hpr : 0 < ∏ i ∈ range r,y i := prod_pos (fun i hi => hy i (mem_range.mp hi))
  exact (log_le_log_iff hpr (pow_pos hA _)).mp (by linarith)

theorem terminal_product_bound (r : ℕ) (m z : ℝ) (y : ℕ → ℝ)
    (hr : 0<r) (hm : (r:ℝ)+1 ≤ m) (hz : 0≤z)
    (hy : ∀ i<r, 0<y i) (ha : Antitone y)
    (hS : ∑ i ∈ range r,y i ≤ 1)
    (hB : z ≤ 1 - (∑ i ∈ range r,y i) + (1-1/m)*y (r-1)) :
    z*(∏ i ∈ range r,y i) ≤ (1-1/m)/((r:ℝ)^(r+1)) := by
  let S := ∑ i ∈ range r,y i
  let B := 1-1/m
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hm' : 0<m := by linarith
  have hB0 : 0 ≤ B := by
    dsimp [B]; have hh := (div_le_one hm').mpr (show 1≤m by linarith)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg (fun i hi => (hy i (mem_range.mp hi)).le)
  have hb : y (r-1) ≤ S/(r:ℝ) := by
    apply (le_div_iff₀ hr').mpr
    calc
      _ = ∑ _ ∈ range r, y (r-1) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum; intro i hi
        have h := mem_range.mp hi
        exact ha (by omega)
  have hh : z ≤ 1-S+(B/(r:ℝ))*S := by
    dsimp [B,S] at hb ⊢
    have hel := mul_le_mul_of_nonneg_left hb hB0
    linarith only [hB, show (1-1/m)*((∑ i ∈ range r,y i)/(r:ℝ)) =
      ((1-1/m)/(r:ℝ))*(∑ i ∈ range r,y i) by ring, hel]
  have hA : 1-B/(r:ℝ) ≤ (r:ℝ)*(B/(r:ℝ)) := by
    rw [mul_div_cancel₀ _ hr'.ne']
    apply (le_of_mul_le_mul_right _ hr')
    calc
      _ = (r:ℝ)-B := by field_simp
      _ ≤ _ := by
        have hh := (div_le_one hm').mpr hm
        apply sub_nonneg.mp
        convert sub_nonneg.mpr hh using 1
        dsimp [B]
        ring
  calc
    _ ≤ (1-S+(B/(r:ℝ))*S)*((S/(r:ℝ))^r) := by
      exact (mul_le_mul_of_nonneg_left (arith_geom_rows r y hr hy) hz).trans
        (mul_le_mul_of_nonneg_right hh (pow_nonneg (div_nonneg hS0 hr'.le) _))
    _ = (S^r*(1-S+(B/(r:ℝ))*S))/((r:ℝ)^r) := by rw [div_pow]; ring
    _ ≤ (B/(r:ℝ))/((r:ℝ)^r) := by
      exact div_le_div_of_nonneg_right (terminal_polynomial r S (B/(r:ℝ))
        hS0 hS (div_nonneg hB0 hr'.le) hA) (by positivity)
    _ = _ := by rw [pow_succ,div_div]; dsimp [B]; rw [mul_comm (r:ℝ)]

end
end FranklV10TerminalProduct
#print axioms FranklV10TerminalProduct.terminal_product_bound
