import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace FranklV22YZLateTwoRootPrice
open Real Set

/-- Closed expression for the genuine constrained minimizer
of dD+a²/d on 0<d≤U. -/
noncomputable def price (U D a : ℝ) :=
  if 0<D ∧ a≤U*sqrt D then 2*a*sqrt D else U*D+a^2/U

theorem price_lower {U D a d : ℝ} (U0 : 0<U) (a0 : 0<a) (d0 : 0<d)
    (du : d≤U) : price U D a≤d*D+a^2/d := by
  unfold price
  split
  next H =>
    have S : (sqrt D)^2=D := sq_sqrt H.1.le
    have C : 0≤(d*sqrt D-a)^2/d := div_nonneg (sq_nonneg _) d0.le
    have E : (d*sqrt D-a)^2/d=d*D+a^2/d-2*a*sqrt D := by
      field_simp [d0.ne']
      linear_combination d^2*S
    rw [E] at C
    linarith
  next H =>
    have Q : D≤a^2/(d*U) := by
      by_cases D0 : D≤0
      · exact D0.trans (div_nonneg (sq_nonneg _) (mul_nonneg d0.le U0.le))
      · have Dp : 0<D := lt_of_not_ge D0
        have S : U*sqrt D<a := lt_of_not_ge (fun P=>H ⟨Dp,P⟩)
        have PP : (U*sqrt D)^2≤a^2 := pow_le_pow_left₀ (mul_nonneg U0.le (sqrt_nonneg _)) S.le _
        have P' : U^2*D≤a^2 := by
          rw [mul_pow,sq_sqrt Dp.le] at PP
          exact PP
        apply (le_div_iff₀ (mul_pos d0 U0)).2
        calc
          D*(d*U) ≤ D*(U*U) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right du U0.le) Dp.le
          _ = U^2*D := by ring
          _ ≤ _ := P'
    have E : d*D+a^2/d-(U*D+a^2/U)=(U-d)*(a^2/(d*U)-D) := by
      field_simp [U0.ne',d0.ne']
      ring
    have J := mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr Q)
    rw [←E] at J
    exact sub_nonneg.mp J

theorem price_attained {U D a : ℝ} (U0 : 0<U) (a0 : 0<a) :
    ∃ d∈Ioc (0:ℝ) U, d*D+a^2/d=price U D a := by
  unfold price
  split
  next H =>
    have Q : 0<sqrt D := sqrt_pos.2 H.1
    refine ⟨a/sqrt D,⟨div_pos a0 Q,(div_le_iff₀ Q).2 H.2⟩,?_⟩
    field_simp [a0.ne',Q.ne']
    linear_combination -a^2 * (sq_sqrt H.1.le)
  next _ => exact ⟨U,⟨U0,le_rfl⟩,rfl⟩

theorem price_exact_inf {U D a : ℝ} (U0 : 0<U) (a0 : 0<a) :
    sInf ((fun d:ℝ=>d*D+a^2/d) '' Ioc (0:ℝ) U)=price U D a := by
  obtain ⟨d,hd,h⟩ := price_attained U0 a0
  have P : price U D a∈((fun d:ℝ=>d*D+a^2/d) '' Ioc (0:ℝ) U) := ⟨d,hd,h⟩
  have L : price U D a∈lowerBounds ((fun d:ℝ=>d*D+a^2/d) '' Ioc (0:ℝ) U) := by
    rintro x ⟨y,hy,rfl⟩
    exact price_lower U0 a0 hy.1 hy.2
  exact le_antisymm (csInf_le ⟨_,L⟩ P) (le_csInf ⟨_,P⟩ L)

end FranklV22YZLateTwoRootPrice
#print axioms FranklV22YZLateTwoRootPrice.price_exact_inf

namespace FranklV22YZLateTwoRootPrice
open Real Set Finset
open scoped BigOperators
noncomputable def twoBranch (U D a b δ m : ℝ) :=
  min (price U D a) (price U D (sqrt (a^2-δ*b/m^2))+δ/m)

theorem actual_D2_cell {m c x D a b δ : ℝ} (m0 : 0<m) (c0 : 0≤c) (cx : c≤x)
    (x0 : 0<x) (a0 : 0<a) (r0 : 0<a^2-δ*b/m^2) :
    (c/m)*twoBranch (x/m) D a b δ m ≤
    (c/m)^2*D+δ*min 0 (c-b)/m^2+a^2 := by
  by_cases cz : c=0
  · subst c
    simp only [zero_div,zero_mul,zero_pow,show (2:ℕ)≠0 by decide,zero_add,zero_sub]
    by_cases B : 0≤b
    · rw [min_eq_right (neg_nonpos.mpr B)]
      have E : (0:ℝ)^2*D+δ * -b/m^2+a^2=a^2-δ*b/m^2 := by ring
      rw [E]
      exact r0.le
    · rw [min_eq_left (neg_nonneg.mpr (le_of_not_ge B))]
      simp [a0.le]
  have d0 : 0<c/m := div_pos (lt_of_le_of_ne c0 (Ne.symm cz)) m0
  have U0 : 0<x/m := div_pos x0 m0
  have DU : c/m≤x/m := div_le_div_of_nonneg_right cx m0.le
  unfold twoBranch
  by_cases bc : b≤c
  · rw [min_eq_left (sub_nonneg.mpr bc),mul_zero,zero_div,add_zero]
    have Q := (min_le_left (price (x/m) D a) (price (x/m) D (sqrt (a^2-δ*b/m^2))+δ/m)).trans (price_lower U0 a0 d0 DU)
    calc
      _ ≤ (c/m)*((c/m)*D+a^2/(c/m)) := mul_le_mul_of_nonneg_left Q d0.le
      _ = _ := by field_simp [m0.ne',cz]; ring
  · rw [min_eq_right (sub_nonpos.mpr (le_of_not_ge bc))]
    have Q := (min_le_right (price (x/m) D a) (price (x/m) D (sqrt (a^2-δ*b/m^2))+δ/m)).trans
      (add_le_add_right (price_lower U0 (sqrt_pos.2 r0) d0 DU) (δ/m))
    calc
      _ ≤ (c/m)*((c/m)*D+(sqrt (a^2-δ*b/m^2))^2/(c/m)+δ/m) :=
        mul_le_mul_of_nonneg_left Q d0.le
      _ = _ := by rw [sq_sqrt r0.le]; field_simp [m0.ne',cz]; ring

theorem true_D2_size_biased_sum {I : Type*} [Fintype I] (v c D x : I→ℝ) (m a b δ : ℝ)
    (m0 : 0<m) (a0 : 0<a) (r0 : 0<a^2-δ*b/m^2)
    (v0 : ∀ i,0≤v i) (c0 : ∀ i,0≤c i) (cx : ∀ i,c i≤x i)
    (x0 : ∀ i,0<x i) (hv : ∑ i,v i=1) :
    (∑ i,v i*(c i/m)*twoBranch (x i/m) (D i) a b δ m)≤∑ i,v i*((c i/m)^2*D i+δ*min 0 (c i-b)/m^2)+a^2 := by
  have C (i : I) := mul_le_mul_of_nonneg_left
    (actual_D2_cell (D:=D i) m0 (c0 i) (cx i) (x0 i) a0 r0) (v0 i)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>C i)
  have B : (∑ i,v i*((c i/m)^2*D i+δ*min 0 (c i-b)/m^2+a^2))=
      (∑ i,v i*((c i/m)^2*D i+δ*min 0 (c i-b)/m^2))+a^2 := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hv,one_mul]
  rw [B] at H
  simpa only [mul_assoc] using H

end FranklV22YZLateTwoRootPrice
#print axioms FranklV22YZLateTwoRootPrice.true_D2_size_biased_sum
