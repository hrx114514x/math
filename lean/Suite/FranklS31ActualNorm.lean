import Suite.FranklV22YZLateSizeBiasedTwoPoint
import Suite.FranklS31Scale

namespace FranklS31ActualNorm
open Finset Real
open FranklV22YZEarlyRawTransfer
set_option maxRecDepth 12000
noncomputable def scale : ℝ := histPrice + (87125 / 100000 : ℝ)
def lowerScale : ℚ := 95773159 / 10000000

/-- The eleven actual coefficients of the official B.5 high fit. -/
def fit (n : ℕ) : ℚ :=
  match n with
  | 0 => -27940238638 / 100000000000
  | 1 => 78112610634 / 100000000000
  | 2 => -237168666714 / 100000000000
  | 3 => 96047986720 / 100000000000
  | 4 => 48023993360 / 100000000000
  | 5 => 28814396016 / 100000000000
  | 6 => -79878555858 / 100000000000
  | 7 => -14427793971 / 100000000000
  | 8 => 10290855720 / 100000000000
  | 9 => 8003998893 / 100000000000
  | 10 => 6403199115 / 100000000000
  | _ => 0

def lowerC (n : ℕ) : ℚ := lowerScale / ((n:ℚ)*((n-1:ℕ):ℚ)) - fit n
def dQ (n : ℕ) : ℚ := (1-(91/100:ℚ)^(n-1))/((n:ℚ)*((n-1:ℕ):ℚ))
noncomputable def c (n : ℕ) : ℝ := scale / ((n:ℝ)*((n-1:ℕ):ℝ)) - (fit n:ℝ)
noncomputable def d (n : ℕ) : ℝ := (dQ n:ℝ)
def rounded (n : ℕ) : ℤ := ⌈1000000000000000 * (dQ n)^2/lowerC n⌉
def acc : ℕ → ℤ
  | 0 => 0
  | n+1 => acc n + rounded (n+2)

theorem acc_eq (n : ℕ) : acc n = ∑ i∈range n,rounded (i+2) := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]

theorem fit_eq_zero_of_gt_ten {n : ℕ} (h : 10<n) : fit n=0 := by
  unfold fit
  split <;> first | rfl | omega

theorem lowerC_pos {n : ℕ} (hn : 2≤n) : 0<lowerC n := by
  by_cases h : 10<n
  · rw [lowerC,fit_eq_zero_of_gt_ten h,sub_zero]
    apply div_pos (by norm_num [lowerScale])
    exact mul_pos (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast (show 0<n-1 by omega))
  · interval_cases n <;> norm_num [lowerC,lowerScale,fit]

theorem c_lower {n : ℕ} (hk : (lowerScale:ℝ) ≤ scale) : (lowerC n:ℝ)≤c n := by
  push_cast [lowerC]
  unfold c
  gcongr

theorem c_pos {n : ℕ} (hn : 2≤n) (hk : (lowerScale:ℝ)≤scale) : 0<c n :=
  (by exact_mod_cast lowerC_pos hn : (0:ℝ)<(lowerC n:ℝ)).trans_le (c_lower hk)

theorem rounded_upper (n : ℕ) (hn : 2≤n) (hk : (lowerScale:ℝ)≤scale) :
    (d n)^2/c n ≤ (rounded n:ℝ)/1000000000000000 := by
  have hlo : 0<(lowerC n:ℝ) := by exact_mod_cast lowerC_pos hn
  calc (d n)^2/c n ≤ (d n)^2/(lowerC n:ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlo (c_lower hk)
    _ ≤ _ := by
      apply (le_div_iff₀ (show (0:ℝ)<1000000000000000 by norm_num)).2
      have H : (1000000000000000:ℚ)*(dQ n)^2/lowerC n ≤ (rounded n:ℚ) := Int.le_ceil _
      have H' := (Rat.cast_le (K:=ℝ)).2 H
      push_cast at H'
      unfold d
      convert H' using 1
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_integer_budget : acc 299 ≤ 14747272082000 := by
  decide +kernel

theorem finite_norm_bound (hk : (lowerScale:ℝ)≤scale) :
    (∑ i∈range 299,(d (i+2))^2/c (i+2)) + 1/(300*scale) < (15095317/1000000000:ℝ) := by
  have HH : (∑ i∈range 299,(d (i+2))^2/c (i+2)) ≤ (acc 299:ℝ)/1000000000000000 := by
    rw [acc_eq,Int.cast_sum,sum_div]
    exact sum_le_sum (fun i _=>rounded_upper (i+2) (by omega) hk)
  have HI : (acc 299:ℝ) ≤ 14747272082000 := by exact_mod_cast checked_integer_budget
  have L : (0:ℝ)<(lowerScale:ℝ) := by norm_num [lowerScale]
  have HT : 1/(300*scale) ≤ 1/(300*(lowerScale:ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) L)
      (mul_le_mul_of_nonneg_left hk (by norm_num))
  refine lt_of_le_of_lt (add_le_add (HH.trans (div_le_div_of_nonneg_right HI (by norm_num))) HT) ?_
  norm_num [lowerScale]


/-- Exact high clock, not a numerical hypothesis in the public norm. -/
theorem scale_lower : (lowerScale:ℝ)≤scale := by
  simpa only [lowerScale,Rat.cast_div,Rat.cast_ofNat,scale] using
    FranklS31Scale.actual_S31_scale_lower

theorem d_eq (n : ℕ) : d n = (1-(91/100:ℝ)^(n-1))/((n:ℝ)*((n-1:ℕ):ℝ)) := by
  unfold d dQ
  push_cast
  rfl

theorem tail_term_le {n : ℕ} (hn : 301≤n) :
    (d n)^2/c n ≤ (1/(scale*((n-1:ℕ):ℝ))-1/(scale*(n:ℝ))) := by
  have hp : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp' : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hs : 0<scale := (by norm_num [lowerScale] : (0:ℝ)<(lowerScale:ℝ)).trans_le scale_lower
  have H : (1-(91/100:ℝ)^(n-1))^2≤1 := by
    have lo : 0≤(91/100:ℝ)^(n-1) := by positivity
    have hi : (91/100:ℝ)^(n-1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi),lo]
  have E : (((n-1:ℕ):ℝ))+1=(n:ℝ) := by
    exact_mod_cast (show n-1+1=n by omega)
  rw [c,d_eq,fit_eq_zero_of_gt_ten (by omega),Rat.cast_zero,sub_zero]
  calc
    _ = (1-(91/100:ℝ)^(n-1))^2/(scale*((n:ℝ)*((n-1:ℕ):ℝ))) := by
      generalize (1-(91/100:ℝ)^(n-1)) = t
      generalize hk : ((n:ℝ)*((n-1:ℕ):ℝ)) = k
      have hK : k≠0 := by rw [←hk]; positivity
      field_simp [hs.ne',hK] <;> ring
    _ ≤ 1/(scale*((n:ℝ)*((n-1:ℕ):ℝ))) :=
      div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by
      generalize (n:ℝ) = y at hp E ⊢
      generalize ((n-1:ℕ):ℝ) = x at hp' E ⊢
      calc
        _ = (y-x)/(scale*(y*x)) := by rw [show y-x=1 by linarith only [E]]
        _ = _ := by field_simp [hs.ne',hp.ne',hp'.ne'] <;> ring

theorem tail_telescopes (k : ℕ) :
    (∑ i∈range k, (1/(scale*((301+i-1:ℕ):ℝ))-1/(scale*((301+i:ℕ):ℝ)))) =
      1/(300*scale)-1/(scale*((300+k:ℕ):ℝ)) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [sum_range_succ,ih]
    rw [show 301+k-1=300+k by omega,show 301+k=300+(k+1) by omega]
    ring

/-- Actual uniform reciprocal dual norm for every truncation, with
all numerical check and the infinite tail separated in Lean. -/
theorem actual_s31_uniform_norm (k : ℕ) :
    (∑ i∈range k,(d (i+2))^2/c (i+2)) ≤ (15095317/1000000000:ℝ) := by
  have H := finite_norm_bound scale_lower
  have HS : 0<scale := (by norm_num [lowerScale] : (0:ℝ)<(lowerScale:ℝ)).trans_le scale_lower
  by_cases h : k≤299
  · have h₁ : (∑ i∈range k,(d (i+2))^2/c (i+2)) ≤ ∑ i∈range 299,(d (i+2))^2/c (i+2) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hi=>mem_range.mpr ((mem_range.mp hi).trans_le h)) (fun i _ _ =>
        div_nonneg (sq_nonneg _) (c_pos (by omega) scale_lower).le)
    exact h₁.trans (by linarith [show (0:ℝ)≤1/(300*scale) by positivity])
  · let t := k-299
    have hk : k=299+t := by dsimp [t]; omega
    rw [hk,sum_range_add]
    have hT : (∑ i∈range t,(d (299+i+2))^2/c (299+i+2)) ≤ 1/(300*scale) := by
      calc
        _ ≤ ∑ i∈range t, (1/(scale*((301+i-1:ℕ):ℝ))-1/(scale*((301+i:ℕ):ℝ))) := by
          apply sum_le_sum
          intro i _
          rw [show 299+i+2=301+i by omega]
          exact tail_term_le (by omega)
        _ ≤ _ := by rw [tail_telescopes]; exact sub_le_self _ (by positivity)
    exact (add_le_add_left hT _).trans H.le

end FranklS31ActualNorm
#print axioms FranklS31ActualNorm.checked_integer_budget
#print axioms FranklS31ActualNorm.finite_norm_bound

#print axioms FranklS31ActualNorm.actual_s31_uniform_norm
