import Suite.FranklV10Reduction
import Suite.FranklV10TerminalProduct
import Suite.FranklThreeRowsSmallFirst
import Suite.FranklScalarTwo

namespace FranklV10SmallBase
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
  FranklV10Minimal FranklV10Compact FranklV10Cutoffs FranklV10Branches
open scoped Classical
noncomputable section

theorem small_two (x c : ℕ → ℝ) (hf : Feasible 2 x c) : objective 2 x c ≤ 0 := by
  obtain ⟨hx,ho,hc,hb⟩ := hf
  have h₁ := hb 0 (by decide)
  have h₂ := hb 1 (by decide)
  simp [budget,sum_range_succ] at h₁ h₂
  have ht := FranklScalarTwo.scalar_two (x 0) (x 1) (c 0)
    (hx 0 (by decide)) (hx 1 (by decide)) (ho (by decide : 0 ≤ 1))
    (hc 0 (by decide)).1 (hc 0 (by decide)).2
  have hm := log_le_log ((hx 0 (by decide)).trans_le (le_max_left _ _)) (max_le h₁ h₂)
  rw [log_one] at hm
  have hn := ht.trans hm
  unfold objective
  norm_num [sum_range_succ, charge,harmonic]
  convert hn using 1 <;> ring

theorem smallThree_of_first_small (x c : ℕ → ℝ) (hf : Feasible 3 x c)
    (hsmall : c 0 ≤ 1/3) : objective 3 x c ≤ 0 := by
  obtain ⟨hx,ho,hc,hb⟩ := hf
  have h₁ := hb 0 (by decide)
  have h₂ := hb 1 (by decide)
  have h₃ := hb 2 (by decide)
  simp [budget,sum_range_succ] at h₁ h₂ h₃
  have h₀ := hc 0 (by decide)
  have h₁c := hc 1 (by decide)
  have h := FranklThreeRowsSmallFirst.three_rows_small_first
    (hx 0 (by decide)) (hx 1 (by decide)) (hx 2 (by decide))
    (ho (by decide : 1 ≤ 2)) h₀.1 hsmall h₁c.1 h₁c.2 h₁ h₂ (by linarith)
  rw [log_one] at h
  unfold objective
  norm_num [sum_range_succ]
  linarith

theorem first_three_no_late_tie {t : ℝ} (ht : 1/3 < t) (ht' : t < 1) :
    harmonic 1*t < (2/3)*(-log (1-t)) := by
  have hs := neglog_strict_scale (show (0:ℝ)<1/10 by norm_num)
    (show 1/10<t by linarith) ht'
  have hN := first3_cutoff_numeric
  have hn := mul_le_mul_of_nonneg_right hN (show 0 ≤ t by linarith)
  norm_num at hs
  linarith

theorem smallThree_binary_first (x c : ℕ → ℝ) (hf : Feasible 3 x c)
    (hc₀ : c 0=1) (hd : c 1=0 ∨ c 1=1 ∨ c 1=1/3) : objective 3 x c ≤ 0 := by
  obtain ⟨hx,ho,hc,hb⟩ := hf
  let x₀ := x 0
  let x₁ := x 1
  let x₂ := x 2
  have hx₀ := hx 0 (by decide)
  have hx₁ := hx 1 (by decide)
  have hx₂ := hx 2 (by decide)
  have hyx := ho (by decide : 0 ≤ 1)
  have hzy := ho (by decide : 1 ≤ 2)
  have h₁ := hb 1 (by decide)
  have h₂ := hb 2 (by decide)
  simp [budget,sum_range_succ,hc₀] at h₁ h₂
  have hbase : charge 3 1 (c 0) = log 2 := by simp [hc₀,charge,harmonic]; norm_num
  have hp_pos : 0 < x 0*x 1*x 2 := mul_pos (mul_pos hx₀ hx₁) hx₂
  have hlog (B : ℝ) (hB : x 0*x 1*x 2 ≤ B) :
      log (x 0)+log (x 1)+log (x 2) ≤ log B := by
    have hh := log_le_log hp_pos hB
    rwa [log_mul (mul_ne_zero hx₀.ne' hx₁.ne') hx₂.ne',log_mul hx₀.ne' hx₁.ne'] at hh
  have hprod : (∏ j ∈ range 3, x j) = x 0*x 1*x 2 := by norm_num [prod_range_succ]
  have hsum : (∑ j ∈ range 3, x j) = x 0+x 1+x 2 := by norm_num [sum_range_succ]
  unfold objective
  norm_num [sum_range_succ,hbase]
  rcases hd with h | h | h
  · rw [h]
    have hc0 : charge 3 2 0 = 0 := by simp [charge]
    rw [hc0,add_zero]
    have hpair : x 0*x 1 ≤ 1/4 := by
      have hm : (x 0+x 1)^2 ≤ (1:ℝ)^2 := by
        gcongr <;> linarith
      nlinarith [sq_nonneg (x 0-x 1)]
    have hZ : x 2 ≤ 1/2 := by linarith
    have hB : x 0*x 1*x 2 ≤ 1/8 := by
      calc
        _ ≤ (1/4:ℝ)*x 2 := mul_le_mul_of_nonneg_right hpair hx₂.le
        _ ≤ _ := by linarith
    have hh := hlog _ hB
    have he : log (1/8:ℝ) = -3*log 2 := by
      rw [show (1/8:ℝ) = ((2:ℝ)^3)⁻¹ by norm_num,log_inv,log_pow]
      norm_num
    rw [he] at hh
    linarith
  · rw [h]
    have hprice : charge 3 2 1 = log (3/2) := by norm_num [charge,harmonic]
    rw [hprice]
    simp [h] at h₂
    have hB := FranklV10TerminalProduct.arith_geom_rows 3 x (by decide) hx
    rw [hprod,hsum] at hB
    have havg : (x 0+x 1+x 2)/3 ≤ 1/3 := by linarith
    have hp : ((x 0+x 1+x 2)/3)^3 ≤ (1/27:ℝ) := by
      rw [show (1/27:ℝ) = ((1/3:ℝ)^3) by norm_num]
      gcongr
    have hh := hlog _ (hB.trans hp)
    have he : log (1/27:ℝ) = -3*(log 2+log (3/2)) := by
      rw [show (1/27:ℝ) = ((3:ℝ)^3)⁻¹ by norm_num,log_inv,log_pow,
        ← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0)]
      norm_num
    rw [he] at hh
    linarith
  · rw [h]
    have hprice : charge 3 2 (1/3) = log (3/2)/3 := by
      have he := charge_terminal_linear (m := 3) (c := 1/3) (by norm_num) le_rfl (by norm_num)
      norm_num [harmonic] at he ⊢
      linarith
    rw [hprice]
    rw [h] at h₂
    have hSum : ∑ i ∈ range 2,x i ≤ 1 := by norm_num [sum_range_succ]; linarith
    have hTerm : x 2 ≤ 1-(∑ i ∈ range 2,x i)+(1-1/(3:ℝ))*x (2-1) := by
      norm_num [sum_range_succ]; linarith
    have hBd := FranklV10TerminalProduct.terminal_product_bound 2 3 (x 2) x
      (by decide) (by norm_num) hx₂.le
      (fun i hi => hx i (by omega)) ho hSum hTerm
    have hp : x 0*x 1*x 2 ≤ 1/12 := by
      norm_num [prod_range_succ] at hBd
      nlinarith
    have hh := hlog _ hp
    have he : log (1/12:ℝ) = -3*log 2-log (3/2) := by
      rw [show (1/12:ℝ) = (((2:ℝ)^3)*(3/2))⁻¹ by norm_num,log_inv,
        log_mul (by norm_num : ((2:ℝ)^3) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0),log_pow]
      norm_num <;> ring
    rw [he] at hh
    linarith

theorem up_to_two (n : ℕ) (hn : n<3) (x c : ℕ → ℝ)
    (hf : Feasible n x c) : objective n x c ≤ 0 := by
  interval_cases n
  · simp [objective]
  · have hp := hf.1 0 (by decide)
    have hb := hf.2.2.2 0 (by decide)
    simp [budget] at hb
    simpa [objective,sum_range_succ] using log_nonpos hp.le hb
  · exact small_two _ _ hf

/-- Original normalized scalar lower-dimensional cases, without additional
coefficient restrictions. -/
theorem up_to_three (n : ℕ) (hn : n<4) (x c : ℕ → ℝ) (hf : Feasible n x c) :
    objective n x c ≤ 0 := by
  by_cases h : n<3
  · exact up_to_two n h x c hf
  have h3 : n=3 := by omega
  subst n
  obtain ⟨y,d,hopt⟩ := minimal_optimizer_exists 3 (by decide)
  have hmax : objective 3 x c ≤ objective 3 y d := by
    by_contra! hlt
    exact hlt.ne (hopt.2 _ _ hf hlt.le).1.symm
  apply hmax.trans
  have hcoeff (i : ℕ) (hi : i<3-1) :=
    coefficient_endpoint_or_tie hopt hi up_to_two
  by_cases hsmall : d 0 ≤ 1/3
  · exact smallThree_of_first_small _ _ hopt.1 hsmall
  have h0 : d 0=1 := by
    rcases hcoeff 0 (by decide) with hh | hh | hh
    · exfalso; rw [hh] at hsmall; norm_num at hsmall
    · exact hh
    · by_cases h1 : d 0=1
      · exact h1
      exfalso
      have hd := hopt.1.2.2.1 0 (by decide)
      have hp := lt_of_le_of_ne hd.2 h1
      norm_num at hh
      exact (first_three_no_late_tie (lt_of_not_ge hsmall) hp).ne (by simpa [mul_neg] using hh)
  have h1 : d 1=0 ∨ d 1=1 ∨ d 1=1/3 := by
    rcases hcoeff 1 (by decide) with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    by_cases he0 : d 1=0
    · exact Or.inl he0
    by_cases he1 : d 1=1
    · exact Or.inr (Or.inl he1)
    have hd := hopt.1.2.2.1 1 (by decide)
    norm_num at hh
    exact Or.inr (Or.inr (terminal_tie_eq (m := 3) (by norm_num)
      (lt_of_le_of_ne hd.1 (Ne.symm he0)) (lt_of_le_of_ne hd.2 he1) (by norm_num; exact hh)))
  exact smallThree_binary_first _ _ hopt.1 h0 h1

end
end FranklV10SmallBase
#print axioms FranklV10SmallBase.up_to_three
