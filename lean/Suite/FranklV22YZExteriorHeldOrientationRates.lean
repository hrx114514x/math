import Suite.FranklV22YZExteriorHeldOrientationDeficit
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZExteriorHistoricalSeed
open Real

theorem held_orientation_exponent_formula (k : ℕ) (K : 1<k) :
    heldOrientationExponent k = 1+((k:ℝ)-1)*log ((k:ℝ)/((k:ℝ)-1))/log k := by
  let n : ℝ := k
  let t := 1/n
  have N : 1<n := by dsimp [n]; exact_mod_cast K
  have N0 : 0<n := by linarith
  have S0 : 0<n-1 := by linarith
  have L0 : 0<log n := log_pos N
  have C : n*t=1 := by dsimp [t]; field_simp
  have U : 1-t=(n-1)/n := by dsimp [t]; field_simp
  unfold heldOrientationExponent
  change n*binEntropy t/log n=1+(n-1)*log (n/(n-1))/log n
  have W : n*binEntropy t=log n+(n-1)*log (n/(n-1)) := by
    unfold binEntropy
    simp only [log_inv]
    have A : -log t=log n := by rw [show t=n⁻¹ by simp [t],log_inv,neg_neg]
    have B : -log (1-t)=log (n/(n-1)) := by
      rw [U,log_div S0.ne' N0.ne',log_div N0.ne' S0.ne']
      ring
    calc
      _ = n*t*(-log t)+(n-n*t)*(-log (1-t)) := by ring
      _ = _ := by rw [A,B,C,one_mul]
  rw [W,add_div,div_self L0.ne']

theorem actual_held_orientation_source_exponent_range (k : ℕ) (K : k=4 ∨ k=8) :
    (k:ℝ)/((k:ℝ)-1) < heldOrientationExponent k ∧ heldOrientationExponent k < 2 := by
  have hk : 1<k := by omega
  let n : ℝ := k
  have N : 1<n := by dsimp [n]; exact_mod_cast hk
  have P : 0<n := by linarith
  have S : 0<n-1 := by linarith
  have L : 0<log n := log_pos N
  have A : log (n/(n-1)) ≤ 1/(n-1) := by
    have M := log_le_sub_one_of_pos (div_pos P S)
    have B : n/(n-1)-1=1/(n-1) := by field_simp <;> ring
    exact M.trans_eq B
  have B : 1/n≤log (n/(n-1)) := by
    have M := one_sub_inv_le_log_of_pos (div_pos P S)
    have B : 1-(n/(n-1))⁻¹=1/n := by
      rw [inv_div]
      field_simp <;> ring
    rwa [B] at M
  have H2 : (1/2:ℝ)<log 2 := (by norm_num : (1/2:ℝ)<0.6931471803).trans log_two_gt_d9
  have Llo : 1<log n := by
    rcases K with K|K <;> subst k
    · change 1<log (4:ℝ)
      rw [show (4:ℝ)=2^2 by norm_num, log_pow]
      norm_num
      linarith only [H2]
    · change 1<log (8:ℝ)
      rw [show (8:ℝ)=2^3 by norm_num, log_pow]
      norm_num
      linarith only [H2]
  have Lhi : log n<(n-1)^2/n := by
    rcases K with K|K <;> subst k
    · change log (4:ℝ)<(4-1)^2/4
      rw [show (4:ℝ)=2^2 by norm_num, log_pow]
      linarith [log_two_lt_d9]
    · change log (8:ℝ)<(8-1)^2/8
      rw [show (8:ℝ)=2^3 by norm_num, log_pow]
      linarith [log_two_lt_d9]
  rw [held_orientation_exponent_formula k hk]
  change n/(n-1)<1+(n-1)*log (n/(n-1))/log n ∧ 1+(n-1)*log (n/(n-1))/log n<2
  constructor
  · have L' : log n/(n-1)<(n-1)*log (n/(n-1)) := by
      apply (div_lt_iff₀ S).2
      calc
        _ < (n-1)^2/n := Lhi
        _ ≤ (n-1)^2*log (n/(n-1)) := by
          rw [div_eq_mul_inv,←one_div]
          exact mul_le_mul_of_nonneg_left B (sq_nonneg _)
        _ = _ := by ring
    have D : 1/(n-1)<(n-1)*log (n/(n-1))/log n :=
      (lt_div_iff₀ L).2 (by rwa [mul_comm,←mul_div_assoc, mul_one])
    calc
      _ = 1+1/(n-1) := by field_simp <;> ring
      _ < _ := add_lt_add_left D _
  · have M : (n-1)*log (n/(n-1)) ≤ 1 := by
      have T := mul_le_mul_of_nonneg_left A S.le
      rw [mul_one_div_cancel S.ne'] at T
      exact T
    have T : (n-1)*log (n/(n-1))/log n < 1 := (div_lt_iff₀ L).2 (by linarith)
    linarith

theorem held_orientation_budget_coefficients :
    heldOrientationExponent 4 / 4 = binEntropy (1/4) / log 4 ∧
    heldOrientationExponent 8 / 8 = binEntropy (1/8) / log 8 := by
  constructor <;> norm_num [heldOrientationExponent] <;> ring

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_held_orientation_source_exponent_range
