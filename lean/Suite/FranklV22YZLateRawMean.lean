import Suite.FranklV22YZLateTwoRootRaw
import Suite.FranklV22YZLateTwoRootRawFull

namespace FranklV22YZLateRawMean
open Real
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateTwoRootRaw

theorem active_root_amount_monotone {m n τ δ b s : ℝ}
    (M : 0<m) (N : m≤n) (Δ : 0≤δ) (B : 0≤b) (S : 0≤s)
    (R : 0<m^2*τ^2-δ*b)
    (H : sqrt (n^2*τ^2-δ*b)≤2*b*s) :
    δ/m+2*(sqrt (m^2*τ^2-δ*b)/m)*s≤δ/n+2*(sqrt (n^2*τ^2-δ*b)/n)*s := by
  have N0 : 0<n := M.trans_le N
  have V : m^2*τ^2≤n^2*τ^2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ M.le N _) (sq_nonneg τ)
  have X : 0<n^2*τ^2-δ*b := R.trans_le (sub_le_sub_right V _)
  let p := sqrt (m^2*τ^2-δ*b)
  let q := sqrt (n^2*τ^2-δ*b)
  have P0 : 0<p := sqrt_pos.2 R
  have Q0 : 0<q := sqrt_pos.2 X
  have PQ : p≤q := sqrt_le_sqrt (sub_le_sub_right V _)
  have PS : p^2=m^2*τ^2-δ*b := sq_sqrt R.le
  have QS : q^2=n^2*τ^2-δ*b := sq_sqrt X.le
  have A : 0<p/m+q/n := add_pos (div_pos P0 M) (div_pos Q0 N0)
  have C : p/m+q/n≤2*b*s*(1/m+1/n) := by
    rw [mul_add]
    simpa only [mul_one_div] using add_le_add
      (div_le_div_of_nonneg_right (PQ.trans H) M.le) (div_le_div_of_nonneg_right H N0.le)
  have G : 0≤1/m-1/n := sub_nonneg.mpr (one_div_le_one_div_of_le M N)
  have E : (q/n-p/m)*(p/m+q/n)=δ*b*(1/m-1/n)*(1/m+1/n) := by
    calc
      _ = q^2/n^2-p^2/m^2 := by rw [←div_pow,←div_pow]; ring
      _ = _ := by rw [QS,PS]; field_simp [M.ne',N0.ne']; ring
  have T := mul_le_mul_of_nonneg_left C (mul_nonneg Δ G)
  have K : 2*s*((q/n-p/m)*(p/m+q/n))=
      δ*(1/m-1/n)*(2*b*s*(1/m+1/n)) := by rw [E]; ring
  rw [←K] at T
  have Z : (δ*(1/m-1/n))*(p/m+q/n)≤(2*s*(q/n-p/m))*(p/m+q/n) := by
    simpa only [mul_assoc] using T
  have Y := (mul_le_mul_right A).1 Z
  change δ/m+2*(p/m)*s≤δ/n+2*(q/n)*s
  linear_combination Y

theorem raw_upper_price_monotone {m n τ D x : ℝ} (M : 0<m) (N : m≤n)
    (X : 0<x) (H : x^2*D≤(m*τ)^2) :
    x*D/m+m*τ^2/x≤x*D/n+n*τ^2/x := by
  have N0 : 0<n := M.trans_le N
  have Q : 0≤m*n*τ^2-x^2*D := by
    apply sub_nonneg.mpr
    calc
      _ ≤ _ := H
      _ = m*m*τ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left N M.le) (sq_nonneg τ)
  have J : 0≤(n-m)*(m*n*τ^2-x^2*D)/(m*n*x) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr N) Q) (by positivity)
  have E : (n-m)*(m*n*τ^2-x^2*D)/(m*n*x)=
      (x*D/n+n*τ^2/x)-(x*D/m+m*τ^2/x) := by
    field_simp [M.ne',N0.ne',X.ne']
    ring
  rwa [E,sub_nonneg] at J

end FranklV22YZLateRawMean
#print axioms FranklV22YZLateRawMean.active_root_amount_monotone
#print axioms FranklV22YZLateRawMean.raw_upper_price_monotone
namespace FranklV22YZLateRawMean
open Real
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateTwoRootRaw

theorem root_squares_active {m τ δ b s : ℝ}
    (M : 0<m) (T : 0<τ) (Δ : 0<δ)
    (R : 0<m^2*τ^2-δ*b)
    (H : δ/m+2*(sqrt (m^2*τ^2-δ*b)/m)*s≤2*τ*s) :
    m*τ+sqrt (m^2*τ^2-δ*b)≤2*b*s := by
  let q := sqrt (m^2*τ^2-δ*b)
  have Q : q^2=m^2*τ^2-δ*b := sq_sqrt R.le
  have Q0 : 0<q := sqrt_pos.2 R
  change δ/m+2*(q/m)*s≤2*τ*s at H
  have E : (δ/m+2*(q/m)*s)*m=δ+2*q*s := by field_simp [M.ne']
  have HH := mul_le_mul_of_nonneg_right H M.le
  rw [E] at HH
  have K : δ≤2*s*(m*τ-q) := by linarith only [HH]
  have J := mul_le_mul_of_nonneg_right K (add_nonneg (mul_nonneg M.le T.le) Q0.le)
  have W : (2*s*(m*τ-q))*(m*τ+q)=δ*(2*b*s) := by
    linear_combination -2*s*Q
  rw [W] at J
  exact (mul_le_mul_left Δ).mp J

theorem raw_lower_branch_uncharged {m τ δ b s : ℝ}
    (M : 0<m) (T : 0<τ) (Δ : 0≤δ) (B : 0<b)
    (R : 0<m^2*τ^2-δ*b)
    (H : 2*b*s≤m*τ+sqrt (m^2*τ^2-δ*b)) :
    min (2*τ*s) (δ/m+2*(sqrt (m^2*τ^2-δ*b)/m)*s)=2*τ*s := by
  apply min_eq_left
  let q := sqrt (m^2*τ^2-δ*b)
  have Q : q^2=m^2*τ^2-δ*b := sq_sqrt R.le
  have Q0 : 0<q := sqrt_pos.2 R
  have E : 0<m*τ+q := add_pos (mul_pos M T) Q0
  have J := mul_le_mul_of_nonneg_left H Δ
  have W : (2*s*(m*τ-q))*(m*τ+q)=δ*(2*b*s) := by
    linear_combination -2*s*Q
  rw [←W] at J
  have K := (mul_le_mul_right E).mp J
  apply (mul_le_mul_right M).1
  have D : (δ/m+2*(q/m)*s)*m=δ+2*q*s := by field_simp [M.ne']
  change (2*τ*s)*m≤(δ/m+2*(q/m)*s)*m
  rw [D]
  linarith only [K]

theorem raw_lower_mixed_price_monotone {m n τ δ b s : ℝ}
    (M : 0<m) (N : m≤n) (T : 0<τ) (Δ : 0≤δ) (B : 0≤b) (S : 0≤s)
    (R : 0<m^2*τ^2-δ*b) :
    min (2*τ*s) (δ/m+2*(sqrt (m^2*τ^2-δ*b)/m)*s)≤
      min (2*τ*s) (δ/n+2*(sqrt (n^2*τ^2-δ*b)/n)*s) := by
  by_cases Z : δ=0
  · subst δ
    have E (u : ℝ) (U : 0<u) : sqrt (u^2*τ^2-(0:ℝ)*b)/u=τ := by
      rw [zero_mul,sub_zero,←mul_pow,sqrt_sq (mul_nonneg U.le T.le)]
      field_simp [U.ne']
    rw [E m M,E n (M.trans_le N)]
    simp
  · have Δ0 : 0<δ := lt_of_le_of_ne Δ (Ne.symm Z)
    have N0 : 0<n := M.trans_le N
    have V : m^2*τ^2≤n^2*τ^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ M.le N _) (sq_nonneg τ)
    have Rn : 0<n^2*τ^2-δ*b := R.trans_le (sub_le_sub_right V _)
    by_cases Bn : (2*τ*s)≤(δ/n+2*(sqrt (n^2*τ^2-δ*b)/n)*s)
    · rw [min_eq_left Bn]
      exact min_le_left _ _
    · have BB := (le_of_not_ge Bn)
      have H := root_squares_active N0 T Δ0 Rn BB
      have Q : sqrt (n^2*τ^2-δ*b)≤2*b*s := by linarith only [H,mul_pos N0 T]
      rw [min_eq_right BB]
      exact (min_le_right _ _).trans (active_root_amount_monotone M N Δ B S R Q)

end FranklV22YZLateRawMean
#print axioms FranklV22YZLateRawMean.raw_lower_mixed_price_monotone
#print axioms FranklV22YZLateRawMean.raw_lower_branch_uncharged
namespace FranklV22YZLateRawMean
open Real
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateTwoRootRaw

theorem raw_upper_branch_uncharged {m τ δ b x D : ℝ}
    (M : 0<m) (X : 0<x) (Δ : 0≤δ) (B : b≤x) (R : 0<m^2*τ^2-δ*b) :
    min (x*D/m+m*τ^2/x) (δ/m+(x*D/m+m*(sqrt (m^2*τ^2-δ*b)/m)^2/x))=
      x*D/m+m*τ^2/x := by
  apply min_eq_left
  have E : (δ/m+(x*D/m+m*(sqrt (m^2*τ^2-δ*b)/m)^2/x))-(x*D/m+m*τ^2/x)=
      δ/m*((x-b)/x) := by
    rw [div_pow,sq_sqrt R.le]
    field_simp [M.ne',X.ne']
    ring
  apply sub_nonneg.mp
  rw [E]
  exact mul_nonneg (div_nonneg Δ M.le) (div_nonneg (sub_nonneg.mpr B) X.le)

theorem original_D2_raw_price_is_nondecreasing {m n τ δ b x d k : ℝ}
    (M : 0<m) (N : m≤n) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B0 : 0≤b) (Bd : b≤d)
    (R : 0<m^2*τ^2-δ*b) (H : d≤x→Bk k (x*x)≤(m*τ)^2) :
    mixRaw k d m τ (sqrt (m^2*τ^2-δ*b)/m) δ x ≤
      mixRaw k d n τ (sqrt (n^2*τ^2-δ*b)/n) δ x := by
  unfold mixRaw priceRaw
  by_cases K : x<d
  · simp only [if_pos K]
    exact raw_lower_mixed_price_monotone M N T Δ B0 (sqrt_nonneg _) R
  · simp only [if_neg K]
    have K' : d≤x := le_of_not_gt K
    have N0 : 0<n := M.trans_le N
    have V : m^2*τ^2≤n^2*τ^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ M.le N _) (sq_nonneg τ)
    have Rn : 0<n^2*τ^2-δ*b := R.trans_le (sub_le_sub_right V _)
    rw [raw_upper_branch_uncharged M X Δ (Bd.trans K') R,
        raw_upper_branch_uncharged N0 X Δ (Bd.trans K') Rn]
    have E : Bk k (x*x)=x^2*(A0 (x*x)-k) := by unfold Bk A0; field_simp [X.ne']; ring
    apply raw_upper_price_monotone M N X
    rw [←E]
    exact H K'

end FranklV22YZLateRawMean
#print axioms FranklV22YZLateRawMean.original_D2_raw_price_is_nondecreasing
