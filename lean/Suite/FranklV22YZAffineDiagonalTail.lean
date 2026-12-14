import Suite.FranklV22YZClosedRateCell
import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22ShiftRatEntropy
namespace FranklV22YZAffineDiagonalTail
open Real Set FranklV22YZExteriorGram FranklV22YZPlaneIntervals FranklV22ShiftEntropyConcave
open FranklV22ShiftRatEntropy FranklV22ShiftRatLog
theorem logarithms :
    (9:ℝ)≤log 10000 ∧ (4:ℝ)≤log 100 ∧ (5/2:ℝ)≤log (50/3) ∧
    log 2≤(7/10:ℝ) ∧ (8:ℝ)≤log 5000 := by
  constructor
  · have A := (directed_log 10000 (by norm_num) (by decide +kernel)).1
    have B : (9:ℚ)≤lower 10000 := by decide +kernel
    exact (by exact_mod_cast B : (9:ℝ)≤(lower 10000:ℝ)).trans A
  constructor
  · have A := (directed_log 100 (by norm_num) (by decide +kernel)).1
    have B : (4:ℚ)≤lower 100 := by decide +kernel
    exact (by exact_mod_cast B : (4:ℝ)≤(lower 100:ℝ)).trans A
  constructor
  · have A := (directed_log (50/3) (by norm_num) (by decide +kernel)).1
    have B : (5/2:ℚ)≤lower (50/3) := by decide +kernel
    have C : ((50/3:ℚ):ℝ)=50/3 := by norm_num
    rw [←C]
    have L : ((5/2:ℚ):ℝ)≤(lower (50/3):ℝ) := Rat.cast_le.mpr B
    push_cast at L
    exact L.trans A
  constructor
  · have A := (directed_log 2 (by norm_num) (by decide +kernel)).2
    have B : upper 2≤(7/10:ℚ) := by decide +kernel
    have L : (upper 2:ℝ)≤((7/10:ℚ):ℝ) := Rat.cast_le.mpr B
    push_cast at L
    exact A.trans L
  · have A := (directed_log 5000 (by norm_num) (by decide +kernel)).1
    have B : (8:ℚ)≤lower 5000 := by decide +kernel
    exact (by exact_mod_cast B : (8:ℝ)≤(lower 5000:ℝ)).trans A

theorem h_lower_small (c a x : ℝ) (hx : 0<x) (H : x≤a) (ha : a≤1)
    (hl : c≤ -log a) : c*x≤h x := by
  have logx := log_le_log hx H
  have P := mul_le_mul_of_nonneg_right (show c≤-log x by linarith) hx.le
  have L := log_nonpos (show 0≤1-x by linarith) (show 1-x≤1 by linarith)
  have M := mul_nonpos_of_nonneg_of_nonpos (show 0≤1-x by linarith) L
  unfold h
  linarith only [P,M]
theorem D_le_sq (x : ℝ) (hx : 0<x) (hx1 : x≤1) : D x x≤x^2 := by
  have H := normalized_debit_upper x hx hx1
  rw [div_le_iff₀ (mul_pos hx hx)] at H
  simpa [pow_two] using H
theorem diag_low (x : ℝ) (hx : 0≤x) (hx' : x≤0.1) :
    D x x≤(0.25:ℝ)*h (x*x) := by
  rcases eq_or_lt_of_le hx with rfl|hx
  · norm_num [D,h]
  have H := D_le_sq x hx (by linarith)
  have M : x*x≤0.01 := by
    have C := mul_le_mul hx' hx' hx.le (by norm_num : (0:ℝ)≤0.1)
    linarith
  have L : (4:ℝ)≤-log 0.01 := by
    rw [show (0.01:ℝ)=(100:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact logarithms.2.1
  have R := h_lower_small 4 0.01 (x*x) (mul_pos hx hx) M (by norm_num) L
  nlinarith only [R,H]
theorem diag_very_low (x : ℝ) (hx : 0≤x) (hx' : x≤0.01) :
    D x x≤(1/9:ℝ)*h (x*x) := by
  rcases eq_or_lt_of_le hx with rfl|hx
  · norm_num [D,h]
  have H := D_le_sq x hx (by linarith)
  have M : x*x≤0.0001 := by
    have C := mul_le_mul hx' hx' hx.le (by norm_num : (0:ℝ)≤0.01)
    linarith
  have L : (9:ℝ)≤-log 0.0001 := by
    rw [show (0.0001:ℝ)=(10000:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact logarithms.1
  have R := h_lower_small 9 0.0001 (x*x) (mul_pos hx hx) M (by norm_num) L
  nlinarith only [R,H]

theorem D_tail_upper (x : ℝ) (hx : 0<x) (hx' : x<1) :
    D x x ≤ (1-x*x)*log 2 := by
  have L : 0<1-x := sub_pos.mpr hx'
  have U : 0<1+x := by linarith
  have S : 1-x*x = (1-x)*(1+x) := by ring
  have P : log (1-x*x)=log (1-x)+log (1+x) := by rw [S,log_mul L.ne' U.ne']
  have K : log (x*x)=log x+log x := log_mul hx.ne' hx.ne'
  have A := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-x))
    (log_nonpos L.le (by linarith))
  have B := mul_le_mul_of_nonneg_left (log_le_log U (show 1+x≤2 by linarith))
    (show 0≤1-x*x by rw [S]; positivity)
  unfold D h
  rw [K,P]
  nlinarith only [A,B]
theorem diag_high_generic (x a c : ℝ) (hx : 0<x) (hx' : x≤1) (ha : 1-x*x≤a) (ha1 : a≤1)
    (hc : 0<c) (hlog : c≤-log a) :
    D x x≤((7/10)/c)*h (x*x) := by
  rcases eq_or_lt_of_le hx' with rfl|hx'
  · simp [D,h]
  have B := D_tail_upper x hx hx'
  have X : 0<1-x*x := by
    have A := mul_lt_mul_of_pos_right hx' hx
    linarith
  have B' := mul_le_mul_of_nonneg_left logarithms.2.2.2.1 X.le
  have C := h_lower_small c a (1-x*x) X ha ha1 hlog
  rw [FranklV22ShiftLateScalar.h_eq_bin,binEntropy_one_sub,←FranklV22ShiftLateScalar.h_eq_bin] at C
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  have E := mul_le_mul_of_nonneg_right (B.trans B') hc.le
  have F := mul_le_mul_of_nonneg_left C (show (0:ℝ)≤7/10 by norm_num)
  nlinarith only [E,F]
#print axioms diag_very_low
end FranklV22YZAffineDiagonalTail
namespace FranklV22YZAffineDiagonalTail
open Real Set FranklV22YZExteriorGram FranklV22YZPlaneIntervals FranklV22ShiftEntropyConcave
open FranklV22ShiftRatEntropy FranklV22ShiftRatLog FranklV22YZClosedRateCell
def checkDiag (l r : ℚ) : Bool := decide
  (0≤l ∧ r≤1 ∧ valid l ∧ valid r ∧ valid (l^2) ∧ valid (r^2) ∧
    2*r*hhi l r ≤ 1.28*hlo (l^2) (r^2))
theorem check_diag_sound (l r : ℚ) (hh : checkDiag l r=true) (x : ℝ)
    (hlx : (l:ℝ)≤x) (hxr : x≤(r:ℝ)) : D x x≤(0.28:ℝ)*h (x*x) := by
  obtain ⟨hL,hR,vL,vR,vL2,vR2,C⟩ := of_decide_eq_true hh
  have hL' : (0:ℝ)≤(l:ℝ) := Rat.cast_nonneg.mpr hL
  have hR' : (r:ℝ)≤1 := by exact_mod_cast hR
  have X := h_cert l r x hL' hlx hxr hR' vL vR
  have x0 := hL'.trans hlx
  have y0 : 0≤(r:ℝ) := x0.trans hxr
  have hx0 : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 (hxr.trans hR')
  have R2 := pow_le_pow_left₀ y0 hR' 2
  norm_num only [one_pow] at R2
  have Y := h_cert (l^2) (r^2) (x*x) (by push_cast; positivity)
    (by push_cast; simpa only [pow_two] using pow_le_pow_left₀ hL' hlx 2)
    (by push_cast; simpa only [pow_two] using pow_le_pow_left₀ x0 hxr 2)
    (by push_cast; exact R2) vL2 vR2
  have Z : ((2*r*hhi l r:ℚ):ℝ)≤((1.28*hlo (l^2) (r^2):ℚ):ℝ) := Rat.cast_le.mpr C
  push_cast at Z
  have V := mul_le_mul hxr X.2 hx0 y0
  unfold D
  linarith only [V,Z,Y.1]
def splitDiag : Nat→ℚ→ℚ→Bool
  | 0,l,r=>checkDiag l r
  | n+1,l,r=>if checkDiag l r then true else splitDiag n l ((l+r)/2) && splitDiag n ((l+r)/2) r
theorem split_diag_sound (n : ℕ) (l r : ℚ) (hc : splitDiag n l r=true) (x : ℝ)
    (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) : D x x≤0.28*h (x*x) := by
  induction n generalizing l r with
  | zero => exact check_diag_sound l r hc x hl hr
  | succ n ih =>
    rw [splitDiag] at hc
    split at hc
    · rename_i C
      exact check_diag_sound l r C x hl hr
    · rw [Bool.and_eq_true] at hc
      by_cases H : x≤(((l+r)/2:ℚ):ℝ)
      · exact ih l ((l+r)/2) hc.1 hl H
      · exact ih ((l+r)/2) r hc.2 (le_of_not_ge H) hr
set_option maxHeartbeats 0 in
theorem exact_diag_compact : splitDiag 12 0.1 0.97=true := by native_decide
theorem diag_global (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    D x x≤0.28*h (x*x) := by
  have U : 0≤h (x*x) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (mul_nonneg hx.1 hx.1) (by nlinarith only [mul_le_mul hx.2 hx.2 hx.1 (by norm_num : (0:ℝ)≤1)])
  rcases le_or_gt x 0.1 with hL|hL
  · have H := diag_low x hx.1 hL
    linarith only [H,U]
  rcases le_or_gt x 0.97 with hR|hR
  · exact split_diag_sound 12 0.1 0.97 exact_diag_compact x (by push_cast; exact hL.le) (by push_cast; exact hR)
  have A : 1-x*x≤0.06 := by
    have H := mul_le_mul hR.le hR.le (by norm_num : (0:ℝ)≤0.97) hx.1
    nlinarith only [H]
  have B : (5/2:ℝ)≤-log 0.06 := by
    rw [show (0.06:ℝ)=(50/3:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact logarithms.2.2.1
  have Z := diag_high_generic x 0.06 (5/2) (by linarith [hx.1,hR]) hx.2 A (by norm_num) (by norm_num) B
  norm_num at Z ⊢
  exact Z
theorem diag_very_high (x : ℝ) (hx : x∈Icc (0.9999:ℝ) 1) :
    D x x≤(7/80:ℝ)*h (x*x) := by
  have A : 1-x*x≤0.0002 := by
    have H := mul_le_mul hx.1 hx.1 (by norm_num : (0:ℝ)≤0.9999) (by linarith [hx.1] : 0≤x)
    nlinarith only [H]
  have B : (8:ℝ)≤-log 0.0002 := by
    rw [show (0.0002:ℝ)=(5000:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact logarithms.2.2.2.2
  have Z := diag_high_generic x 0.0002 8 (by linarith [hx.1]) hx.2 A (by norm_num) (by norm_num) B
  norm_num at Z ⊢
  exact Z
#print axioms diag_global
#print axioms diag_very_high
end FranklV22YZAffineDiagonalTail
namespace FranklV22YZAffineDiagonalTail
open Real Set FranklV22YZExteriorGram FranklV22ShiftEntropyConcave
theorem actual_tail_left (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ht : x≤0.01 ∨ 0.9999≤x) :
    D x y≤0.18*sqrt (h (x*x))*sqrt (h (y*y)) := by
  have X : 0≤h (x*x) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (mul_nonneg hx.1 hx.1)
      (by nlinarith only [mul_le_mul hx.2 hx.2 hx.1 (by norm_num : (0:ℝ)≤1)])
  have Y : 0≤h (y*y) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (mul_nonneg hy.1 hy.1)
      (by nlinarith only [mul_le_mul hy.2 hy.2 hy.1 (by norm_num : (0:ℝ)≤1)])
  have M : D x x≤(1/9:ℝ)*h (x*x) := by
    rcases ht with H|H
    · exact diag_very_low x hx.1 H
    · have K := diag_very_high x ⟨H,hx.2⟩
      linarith only [K,X]
  have N := diag_global y hy
  have S := mul_le_mul (sqrt_le_sqrt M) (sqrt_le_sqrt N) (sqrt_nonneg _) (sqrt_nonneg _)
  rw [sqrt_mul (by norm_num : (0:ℝ)≤1/9),sqrt_mul (by norm_num : (0:ℝ)≤0.28)] at S
  have C : sqrt (1/9:ℝ)*sqrt (0.28:ℝ)≤(0.18:ℝ) := by
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤1/9)]
    apply sqrt_le_iff.mpr
    norm_num
  calc
    _ ≤ _ := exterior_gram hx.1 hx.2 hy.1 hy.2
    _ ≤ _ := S
    _ = (sqrt (1/9:ℝ)*sqrt 0.28)*(sqrt (h (x*x))*sqrt (h (y*y))) := by ring
    _ ≤ _ := by
      have Z := mul_le_mul_of_nonneg_right C (mul_nonneg (sqrt_nonneg (h (x*x))) (sqrt_nonneg (h (y*y))))
      nlinarith only [Z]
theorem actual_affine_tail (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ht : x≤0.01 ∨ 0.9999≤x ∨ y≤0.01 ∨ 0.9999≤y) :
    D x y≤0.18*sqrt (h (x*x))*sqrt (h (y*y)) := by
  rcases ht with H|H|H|H
  · exact actual_tail_left x y hx hy (Or.inl H)
  · exact actual_tail_left x y hx hy (Or.inr H)
  · have T := actual_tail_left y x hy hx (Or.inl H)
    have L : D x y=D y x := by unfold D; rw [mul_comm x y]; ring
    rw [L]
    convert T using 1 <;> ring
  · have T := actual_tail_left y x hy hx (Or.inr H)
    have L : D x y=D y x := by unfold D; rw [mul_comm x y]; ring
    rw [L]
    convert T using 1 <;> ring
#print axioms actual_affine_tail
end FranklV22YZAffineDiagonalTail
