import Suite.FranklV22YZLateTwoRootPrice
import Suite.FranklV22YZLateRawMean

namespace FranklV22YZLateFittedMean
open Real Set
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateRawMean
noncomputable def root (m τ δ b : ℝ) := sqrt (m^2*τ^2-δ*b)
noncomputable def alternate (m τ δ b D x : ℝ) := δ/m+price (x/m) D (root m τ δ b/m)
noncomputable def Cval (m τ D x : ℝ) := x*D/m+m*τ^2/x

theorem first_price_grows {m n τ D x : ℝ} (M : 0<m) (N : m≤n) (T : 0<τ) (X : 0<x) :
    price (x/m) D τ≤price (x/n) D τ := by
  have J := M.trans_le N
  obtain ⟨d,hd,E⟩ := price_attained (div_pos X J) T (D:=D)
  rw [←E]
  exact price_lower (div_pos X M) T hd.1 (hd.2.trans (div_le_div_of_nonneg_left X.le M N))

theorem alternate_formula_constrained {m τ δ b D x : ℝ} (M : 0<m) (X : 0<x)
    (R : 0<m^2*τ^2-δ*b) (A : ¬(0<D ∧ root m τ δ b≤x*sqrt D)) :
    alternate m τ δ b D x=Cval m τ D x+(δ/m)*(1-b/x) := by
  have E : ¬(0<D ∧ root m τ δ b/m≤x/m*sqrt D) := by
    rintro ⟨D0,Q⟩
    apply A
    refine ⟨D0,?_⟩
    have J := (div_le_iff₀ M).1 Q
    convert J using 1 <;> field_simp [M.ne'] <;> ring
  unfold alternate Cval price
  rw [if_neg E,div_pow]
  unfold root
  rw [sq_sqrt R.le]
  field_simp [M.ne',X.ne']
  ring

theorem alternate_formula_unconstrained {m τ δ b D x : ℝ} (M : 0<m)
    (D0 : 0<D) (A : root m τ δ b≤x*sqrt D) :
    alternate m τ δ b D x=δ/m+2*(root m τ δ b/m)*sqrt D := by
  have E : root m τ δ b/m≤x/m*sqrt D := by
    have H := div_le_div_of_nonneg_right A M.le
    convert H using 1 <;> ring
  unfold alternate price
  rw [if_pos ⟨D0,E⟩]

theorem first_formula_constrained {m τ D x : ℝ} (M : 0<m) (X : 0<x)
    (A : ¬(0<D ∧ m*τ≤x*sqrt D)) :
    price (x/m) D τ=Cval m τ D x := by
  have E : ¬(0<D ∧ τ≤x/m*sqrt D) := by
    rintro ⟨D0,Q⟩
    apply A
    refine ⟨D0,?_⟩
    have H := mul_le_mul_of_nonneg_left Q M.le
    convert H using 1 <;> field_simp [M.ne'] <;> ring
  unfold price Cval
  rw [if_neg E]
  field_simp [M.ne',X.ne']
  ring

theorem first_formula_unconstrained {m τ D x : ℝ} (M : 0<m)
    (D0 : 0<D) (A : m*τ≤x*sqrt D) :
    price (x/m) D τ=2*τ*sqrt D := by
  have E := div_le_div_of_nonneg_right A M.le
  have F : τ≤x/m*sqrt D := by
    convert E using 1 <;> field_simp [M.ne'] <;> ring
  unfold price
  rw [if_pos ⟨D0,F⟩]

theorem alternate_boundary {m τ δ b D x : ℝ} (M : 0<m) (X : 0<x)
    (R : 0<m^2*τ^2-δ*b) (D0 : 0<D)
    (A : root m τ δ b=x*sqrt D) :
    alternate m τ δ b D x=Cval m τ D x+(δ/m)*(1-b/x) := by
  rw [alternate_formula_unconstrained M D0 A.le]
  have E : (root m τ δ b)^2=m^2*τ^2-δ*b := sq_sqrt R.le
  rw [A,mul_pow,sq_sqrt D0.le] at E
  rw [A]
  unfold Cval
  field_simp [M.ne',X.ne']
  ring_nf
  rw [sq_sqrt D0.le]
  linear_combination m*E

end FranklV22YZLateFittedMean
#print axioms FranklV22YZLateFittedMean.alternate_boundary
#print axioms FranklV22YZLateFittedMean.first_price_grows
namespace FranklV22YZLateFittedMean
open Real Set
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateRawMean

theorem root_grows {m n τ δ b : ℝ} (M : 0<m) (N : m≤n) :
    root m τ δ b≤root n τ δ b :=
  sqrt_le_sqrt (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ M.le N _) (sq_nonneg τ)) _)

theorem root_le_full {m τ δ b : ℝ} (M : 0<m) (T : 0<τ) (Δ : 0≤δ) (B : 0≤b) :
    root m τ δ b≤m*τ := by
  have H := sqrt_le_sqrt (sub_le_self (m^2*τ^2) (mul_nonneg Δ B))
  rw [←mul_pow,sqrt_sq (mul_nonneg M.le T.le)] at H
  simpa only [root,mul_pow] using H

theorem root_domain_grows {m n τ δ b : ℝ} (M : 0<m) (N : m≤n)
    (R : 0<m^2*τ^2-δ*b) : 0<n^2*τ^2-δ*b :=
  R.trans_le (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ M.le N _) (sq_nonneg τ)) _)

theorem constrained_grows_small_x {m n τ δ b D x : ℝ}
    (M : 0<m) (N : m≤n) (X : 0<x) (Δ : 0≤δ) (B : x≤b)
    (H : x^2*D≤(m*τ)^2) :
    Cval m τ D x+(δ/m)*(1-b/x)≤Cval n τ D x+(δ/n)*(1-b/x) := by
  have F := raw_upper_price_monotone M N X H
  have L : δ/n≤δ/m := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le M N) Δ
  have G : 1-b/x≤0 := sub_nonpos.mpr ((le_div_iff₀ X).2 (by simpa using B))
  exact add_le_add F (mul_le_mul_of_nonpos_right L G)

theorem constrained_x_square {m τ δ b D x : ℝ}
    (M : 0<m) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B0 : 0≤b)
    (H : ¬(0<D ∧ root m τ δ b<x*sqrt D)) :
    x^2*D≤(m*τ)^2 := by
  by_cases D0 : 0<D
  · have Q : x*sqrt D≤root m τ δ b := le_of_not_gt fun J=>H ⟨D0,J⟩
    have F := pow_le_pow_left₀ (mul_nonneg X.le (sqrt_nonneg _))
      (Q.trans (root_le_full M T Δ B0)) 2
    rw [mul_pow,sq_sqrt D0.le] at F
    exact F
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (le_of_not_gt D0)).trans (sq_nonneg _)

theorem alternate_grows_small_x {m n τ δ b D x : ℝ}
    (M : 0<m) (N : m≤n) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B : x≤b)
    (R : 0<m^2*τ^2-δ*b) :
    alternate m τ δ b D x≤alternate n τ δ b D x := by
  have N0 : 0<n := M.trans_le N
  have B0 : 0≤b := X.le.trans B
  have Rn := root_domain_grows M N R
  by_cases Kn : 0<D ∧ root n τ δ b≤x*sqrt D
  · have Km := (root_grows M N).trans Kn.2
    rw [alternate_formula_unconstrained M Kn.1 Km,
      alternate_formula_unconstrained N0 Kn.1 Kn.2]
    exact active_root_amount_monotone M N Δ B0 (sqrt_nonneg _) R
      (Kn.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right B (sqrt_nonneg D), mul_nonneg B0 (sqrt_nonneg D)]))
  · by_cases Km : 0<D ∧ root m τ δ b≤x*sqrt D
    · let t := sqrt ((x^2*D+δ*b)/τ^2)
      have J : 0<x^2*D+δ*b := add_pos_of_pos_of_nonneg
        (mul_pos (pow_pos X _) Km.1) (mul_nonneg Δ B0)
      have T0 : 0<t := sqrt_pos.2 (div_pos J (pow_pos T _))
      have TS : t^2*τ^2=x^2*D+δ*b := by
        unfold t
        rw [sq_sqrt (div_nonneg J.le (sq_nonneg τ))]
        field_simp [T.ne']
      have RT : 0<t^2*τ^2-δ*b := by rw [TS]; linarith only [mul_pos (pow_pos X 2) Km.1]
      have EQ : root t τ δ b=x*sqrt D := by
        unfold root
        rw [TS,add_sub_cancel_right,sqrt_mul (sq_nonneg x),sqrt_sq X.le]
      have SQ (u : ℝ) (H : 0<u^2*τ^2-δ*b) :
          (root u τ δ b)^2=u^2*τ^2-δ*b := sq_sqrt H.le
      have S1 : (root m τ δ b)^2≤(x*sqrt D)^2 :=
        pow_le_pow_left₀ (sqrt_nonneg (m^2*τ^2-δ*b)) Km.2 2
      rw [SQ m R,mul_pow,sq_sqrt Km.1.le] at S1
      have S2 : (x*sqrt D)^2≤(root n τ δ b)^2 :=
        pow_le_pow_left₀ (mul_nonneg X.le (sqrt_nonneg D))
        ((lt_of_not_ge (fun P=>Kn ⟨Km.1,P⟩)).le) 2
      rw [SQ n Rn,mul_pow,sq_sqrt Km.1.le] at S2
      have mt : m≤t := by
        by_contra Q
        have F := mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (lt_of_not_ge Q) T0.le (by decide : (2:ℕ)≠0)) (pow_pos T 2)
        linarith only [F,TS,S1]
      have tn : t≤n := by
        by_contra Q
        have F := mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (lt_of_not_ge Q) N0.le (by decide : (2:ℕ)≠0)) (pow_pos T 2)
        linarith only [F,TS,S2]
      have L : alternate m τ δ b D x≤alternate t τ δ b D x := by
        rw [alternate_formula_unconstrained M Km.1 Km.2,
          alternate_formula_unconstrained T0 Km.1 EQ.le]
        apply active_root_amount_monotone M mt Δ B0 (sqrt_nonneg _) R
        change root t τ δ b≤_
        rw [EQ]
        nlinarith only [mul_le_mul_of_nonneg_right B (sqrt_nonneg D),mul_nonneg B0 (sqrt_nonneg D)]
      have V : alternate t τ δ b D x≤alternate n τ δ b D x := by
        rw [alternate_boundary T0 X RT Km.1 EQ,alternate_formula_constrained N0 X Rn Kn]
        apply constrained_grows_small_x T0 tn X Δ B
        rw [mul_pow,TS]
        linarith only [mul_nonneg Δ B0]
      exact L.trans V
    · rw [alternate_formula_constrained M X R Km,alternate_formula_constrained N0 X Rn Kn]
      apply constrained_grows_small_x M N X Δ B
      exact constrained_x_square M T X Δ B0 (fun ⟨D0,H⟩=>Km ⟨D0,H.le⟩)

end FranklV22YZLateFittedMean
#print axioms FranklV22YZLateFittedMean.alternate_grows_small_x
namespace FranklV22YZLateFittedMean
open Real Set
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateRawMean

theorem active_alternate_large_x {m τ δ b D x : ℝ}
    (M : 0<m) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B0 : 0≤b) (B : b<x)
    (R : 0<m^2*τ^2-δ*b)
    (H : alternate m τ δ b D x<price (x/m) D τ) :
    0<D ∧ root m τ δ b≤x*sqrt D ∧ root m τ δ b≤2*b*sqrt D := by
  have SQ : (root m τ δ b)^2=m^2*τ^2-δ*b := sq_sqrt R.le
  have Roots := root_le_full M T Δ B0
  have Rp : 0<root m τ δ b := sqrt_pos.2 R
  have Δ1 : 0<δ := by
    by_contra J
    have Z : δ=0 := le_antisymm (le_of_not_gt J) Δ
    subst δ
    have E : root m τ 0 b/m=τ := by
      unfold root
      rw [zero_mul,sub_zero,←mul_pow,sqrt_sq (mul_nonneg M.le T.le)]
      field_simp [M.ne']
    unfold alternate at H
    rw [E,zero_div,zero_add] at H
    exact (lt_irrefl _) H
  have A : 0<D ∧ root m τ δ b≤x*sqrt D := by
    by_contra J
    have K : ¬(0<D ∧ m*τ≤x*sqrt D) := fun ⟨P,Q⟩=>J ⟨P,Roots.trans Q⟩
    rw [alternate_formula_constrained M X R J,first_formula_constrained M X K] at H
    have R : 0≤(δ/m)*(1-b/x) := mul_nonneg (div_nonneg Δ M.le)
      (sub_nonneg.mpr ((div_le_iff₀ X).2 (by simpa using B.le)))
    linarith
  refine ⟨A.1,A.2,?_⟩
  by_cases K : m*τ≤x*sqrt D
  · rw [alternate_formula_unconstrained M A.1 A.2,first_formula_unconstrained M A.1 K] at H
    have Q := root_squares_active M T Δ1 R H.le
    change m*τ+root m τ δ b≤_ at Q
    have E : 0<m*τ := mul_pos M T
    change root m τ δ b≤_
    linarith only [E,Q]
  · have K' : ¬(0<D ∧ m*τ≤x*sqrt D) := fun ⟨_,P⟩=>K P
    rw [alternate_formula_unconstrained M A.1 A.2,first_formula_constrained M X K'] at H
    have E : (δ/m+2*(root m τ δ b/m)*sqrt D-Cval m τ D x)*(m*x)=
        δ*(x-b)-(x*sqrt D-root m τ δ b)^2 := by
      unfold Cval
      field_simp [M.ne',X.ne']
      ring_nf
      rw [sq_sqrt A.1.le]
      rw [SQ]
      ring
    have W := mul_neg_of_neg_of_pos (sub_neg.mpr H) (mul_pos M X)
    rw [E] at W
    have S : (x*sqrt D-root m τ δ b)^2≤(m*τ-root m τ δ b)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr A.2) (sub_le_sub_right (le_of_not_ge K) _) _
    have J : (m*τ-root m τ δ b)^2≤δ*b := by
      nlinarith only [SQ,mul_nonneg Rp.le (sub_nonneg.mpr Roots)]
    have XB : x<2*b := by
      have P : δ*(x-b)<δ*b := by linarith only [W,S,J]
      exact (by linarith only [(mul_lt_mul_left Δ1).1 P] : x<2*b)
    exact A.2.trans (mul_le_mul_of_nonneg_right XB.le (sqrt_nonneg _))

theorem original_D2_fitted_price_is_nondecreasing {m n τ δ b D x : ℝ}
    (M : 0<m) (N : m≤n) (T : 0<τ) (X : 0<x) (Δ : 0≤δ) (B0 : 0≤b)
    (R : 0<m^2*τ^2-δ*b) :
    min (price (x/m) D τ) (alternate m τ δ b D x)≤
      min (price (x/n) D τ) (alternate n τ δ b D x) := by
  have F := first_price_grows M N T X (D:=D)
  by_cases B : x≤b
  · exact min_le_min F (alternate_grows_small_x M N T X Δ B R)
  · by_cases H : price (x/n) D τ≤alternate n τ δ b D x
    · rw [min_eq_left H]
      exact (min_le_left _ _).trans F
    · have H' := lt_of_not_ge H
      have N0 : 0<n := M.trans_le N
      have An := active_alternate_large_x N0 T X Δ B0 (lt_of_not_ge B) (root_domain_grows M N R) H'
      have Am := (root_grows M N (τ:=τ) (δ:=δ) (b:=b)).trans An.2.1
      rw [min_eq_right H'.le]
      apply (min_le_right _ _).trans
      rw [alternate_formula_unconstrained M An.1 Am,alternate_formula_unconstrained N0 An.1 An.2.1]
      exact active_root_amount_monotone M N Δ B0 (sqrt_nonneg _) R An.2.2

end FranklV22YZLateFittedMean
#print axioms FranklV22YZLateFittedMean.original_D2_fitted_price_is_nondecreasing
