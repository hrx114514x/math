import Suite.PrattV40QuantitativeElementarySieve
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem elementary_circle_large_sieve_at_scale {I : Type*} (F : Finset I) (a : I → ℝ)
    (M : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hF : (F.card : ℝ) ≤ L^4) (hM : 2*L^6 ≤ M)
    (ha : ∀ i ∈ F, 0 ≤ a i ∧ a i < 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z : ℤ, 1/L^4 ≤ |a i-a j-z|)
    (f : ℕ → ℂ) :
    (∑ i ∈ F, ‖∑ j ∈ Finset.range M, f j * circlePhase (a i)^j‖^2) ≤
      2*(M : ℝ) * ∑ j ∈ Finset.range M, ‖f j‖^2 := by
  have hL' : (0 : ℝ) < L := (by norm_num : (0:ℝ)<1).trans_le hL
  let δ := 1/L^4
  let r := 1/L^2
  have H := elementary_circle_large_sieve F a M δ r (by dsimp [δ]; positivity)
    (by dsimp [r]; positivity) ha hsep f
  have hbound : (2*r/δ+1)/(2*δ)+(F.card : ℝ)/(2*r) ≤ 2*L^6 := by
    have hr : 0 ≤ 2*r := by dsimp [r]; positivity
    calc
      _ ≤ (2*r/δ+1)/(2*δ)+L^4/(2*r) :=
        add_le_add_left (div_le_div_of_nonneg_right hF hr) _
      _ = (3/2)*L^6+(1/2)*L^4 := by
        dsimp [r,δ]
        field_simp <;> ring
      _ ≤ _ := by linarith [pow_le_pow_right₀ hL (show 4 ≤ 6 by decide)]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith [hbound,hM]

/-- Source §3 has s≥10 log n and M≥2^s; this quantitatively implies
the stronger-than-needed interval length condition for the elementary sieve. -/
theorem original_prefix_geom_scale (n : ℝ) (s M : ℕ)
    (hn : (2:ℝ)^14 ≤ n) (hs : 10*Real.log n ≤ s) (hM : 2^s ≤ M) :
    2*(2*n)^6 ≤ (M : ℝ) := by
  have hn' : 0 < n := (by norm_num : (0:ℝ)<(2:ℝ)^14).trans_le hn
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^14) hn
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₂' : (13/2 : ℝ) ≤ 10*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnlog : 0 ≤ Real.log n := (mul_nonneg (by norm_num) h₂).trans hlog
  suffices h : 2*(2*n)^6 ≤ (2:ℝ)^s from h.trans (by exact_mod_cast hM)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).1
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn'.ne', Real.log_pow]
  have h₃ := mul_le_mul_of_nonneg_right hs h₂
  have h₄ := mul_le_mul_of_nonneg_right h₂' hnlog
  push_cast at hlog ⊢
  linarith only [hlog,h₃,h₄]

/-- When n is large at the many-group scale, the k-th interval is no
larger than n^(5/4) in logarithmic coordinates. -/
theorem original_many_group_log_scale (n : ℝ) (i : ℕ)
    (hn : 0 < n) (hi : (i:ℝ) ≤ Real.sqrt (Real.log n))
    (hbig : 16*(Real.log 1000)^2 ≤ Real.log n) :
    Real.log ((1000:ℝ)^i*n) ≤ (5/4)*Real.log n := by
  have h0 : 0 ≤ Real.log (1000:ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ Real.log n := (by positivity : 0 ≤ 16*(Real.log 1000)^2).trans hbig
  have hs : 4*Real.log 1000 ≤ Real.sqrt (Real.log n) := by
    apply (Real.le_sqrt (by positivity) h1).2
    nlinarith only [hbig]
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log n))
  rw [show Real.sqrt (Real.log n)*Real.sqrt (Real.log n)=Real.log n by
    exact Real.mul_self_sqrt h1] at hh
  have hi' := mul_le_mul_of_nonneg_right hi h0
  rw [Real.log_mul (by positivity) hn.ne', Real.log_pow]
  linarith only [hh,hi']

/-- Source §5 has log M≥8 log n, and the maximal target label is 2n_k. -/
theorem original_many_group_sieve_length (n nk : ℝ) (M : ℕ)
    (hn : (2:ℝ)^14 ≤ n) (hnk : 0 < nk) (hM : 0 < M)
    (hlog : Real.log nk ≤ (5/4)*Real.log n)
    (hbudget : 8*Real.log n ≤ Real.log M) : 2*(2*nk)^6 ≤ (M:ℝ) := by
  have hn' : 0 < n := (by norm_num : (0:ℝ)<(2:ℝ)^14).trans_le hn
  have hlogn := Real.log_le_log (by positivity : 0 < (2:ℝ)^14) hn
  rw [Real.log_pow] at hlogn
  apply (Real.log_le_log_iff (by positivity) (by exact_mod_cast hM)).1
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hnk.ne']
  push_cast at hlogn ⊢
  linarith only [hlogn,hlog,hbudget]

#print axioms elementary_circle_large_sieve_at_scale
#print axioms original_prefix_geom_scale
#print axioms original_many_group_log_scale
#print axioms original_many_group_sieve_length
end
end QuantitativePratt
