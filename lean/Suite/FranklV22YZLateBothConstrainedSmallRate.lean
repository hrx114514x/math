import Suite.FranklV22YZLateActualHighEdgeConstrained

namespace FranklV22YZLateBothConstrainedSmallRate
open Real
open FranklV22YZLateTwoRootPrice (twoBranch price)

theorem price_of_sq_guard {U D a : ℝ} (U0 : 0<U) (A0 : 0<a)
    (C : U^2*D≤a^2) :
    price U D a=U*D+a^2/U := by
  unfold price
  split
  · next H =>
    have hh : (U*sqrt D)^2 ≤ a^2 := by rw [mul_pow,sq_sqrt H.1.le]; exact C
    have hh' : U*sqrt D=a := by
      have P : 0≤U*sqrt D := mul_nonneg U0.le (sqrt_nonneg _)
      apply le_antisymm _ H.2
      by_contra! L
      exact (not_lt_of_ge hh) (by nlinarith only [mul_pos (sub_pos.mpr L) (add_pos_of_nonneg_of_pos P A0)])
    have hs : (sqrt D)^2=D := sq_sqrt H.1.le
    field_simp [U0.ne']
    rw [←hh']
    linear_combination U^2*hs
  · rfl

theorem both_constrained_exact_small_rate {x m D τ δ b : ℝ}
    (X0 : 0<x) (M0 : 0<m) (T0 : 0<τ)
    (R : 0<τ^2-δ*b/m^2)
    (S₁ : (x/m)^2*D≤τ^2) (S₂ : (x/m)^2*D≤τ^2-δ*b/m^2) :
    twoBranch (x/m) D τ b δ m =
      (x/m)*D+τ^2*m/x+min 0 (δ/m-δ*b/(m*x)) := by
  have U0 := div_pos X0 M0
  let a₂ := sqrt (τ^2-δ*b/m^2)
  have R2 : a₂^2=τ^2-δ*b/m^2 := sq_sqrt R.le
  rw [←R2] at S₂
  unfold twoBranch
  rw [price_of_sq_guard U0 T0 S₁,price_of_sq_guard U0 (sqrt_pos.2 R) S₂,R2]
  have L : (x/m)*D+τ^2/(x/m)=(x/m)*D+τ^2*m/x := by
    field_simp [X0.ne',M0.ne'] <;> ring
  have H : (x/m)*D+(τ^2-δ*b/m^2)/(x/m)+δ/m =
      ((x/m)*D+τ^2*m/x)+(δ/m-δ*b/(m*x)) := by
    field_simp [X0.ne',M0.ne'] <;> ring
  rw [L,H,add_min,add_zero]

end FranklV22YZLateBothConstrainedSmallRate
#print axioms FranklV22YZLateBothConstrainedSmallRate.both_constrained_exact_small_rate
