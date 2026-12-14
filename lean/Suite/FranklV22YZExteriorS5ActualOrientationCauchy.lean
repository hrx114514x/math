import Suite.FranklV22YZExteriorS5ActualOrientationMoments
import Suite.FranklV22YZExteriorS5OriginalEntropyCurvature

namespace FranklV22YZExteriorS5ActualOrientationCauchy
open Finset Real Set
open FranklV22YZExteriorS5OriginalEntropyCurvature
open scoped BigOperators
variable {A C : Type*} [Fintype A] [Fintype C]

/-- Conditional finite Cauchy for the two actual orientation likelihoods.
In particular, no positive-support convention is needed for zero terms. -/
theorem original_orientation_gram_conditional (p x y : A→ℝ)
    (P : ∀ a,0≤p a) (X : ∀ a,0≤x a) (Y : ∀ a,0≤y a) :
    (∑ a,p a*√(x a*y a))≤√((∑ a,p a*x a)*(∑ a,p a*y a)) := by
  let f := fun a=>√(p a)*√(x a)
  let g := fun a=>√(p a)*√(y a)
  have T (a : A) : f a*g a=p a*√(x a*y a) := by
    change √(p a)*√(x a)*(√(p a)*√(y a))=_
    rw [Real.sqrt_mul (X a)]
    calc
      _ = (√(p a)*√(p a))*(√(x a)*√(y a)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (P a)]
  have F (a : A) : (f a)^2=p a*x a := by
    change (√(p a)*√(x a))^2=_
    rw [mul_pow,Real.sq_sqrt (P a),Real.sq_sqrt (X a)]
  have G (a : A) : (g a)^2=p a*y a := by
    change (√(p a)*√(y a))^2=_
    rw [mul_pow,Real.sq_sqrt (P a),Real.sq_sqrt (Y a)]
  have S := sum_mul_sq_le_sq_mul_sq (univ : Finset A) f g
  simp only [T,F,G] at S
  exact (Real.le_sqrt (sum_nonneg fun a _=>mul_nonneg (P a) (sqrt_nonneg _))
    (mul_nonneg (sum_nonneg fun a _=>mul_nonneg (P a) (X a))
      (sum_nonneg fun a _=>mul_nonneg (P a) (Y a)))).2 S

/-- Second Cauchy on C; literal entropy weight and the zero convention at
u=1. The choice of x may be the geometric mean of both orientation masses. -/
theorem original_orientation_dispersion_cauchy
    (p u x : C→ℝ) (P : ∀ c,0≤p c) (U : ∀ c,u c∈Icc (0:ℝ) 1)
    (Zero : ∀ c,u c=1→x c=0) :
    (∑ c,p c*x c)^2 ≤ (∑ c,p c*entropyWeight (u c)) *
      (∑ c,p c*(x c)^2/entropyWeight (u c)) := by
  let v := fun c=>entropyWeight (u c)
  have V (c : C) : 0≤v c := by
    unfold v entropyWeight
    split
    · norm_num
    · exact mul_nonneg (U c).1 (sub_nonneg.mpr (U c).2)
  have Z (c : C) (H : v c=0) : x c=0 := by
    unfold v entropyWeight at H
    split at H
    · norm_num at H
    · rename_i T
      rcases mul_eq_zero.mp H with L | R
      · exfalso
        apply T
        rw [L]
        norm_num
      · exact Zero c (by linarith only [R])
  let f := fun c=>√(p c)*√(v c)
  let g := fun c=>√(p c)*(x c/√(v c))
  have T (c : C) : f c*g c=p c*x c := by
    by_cases E : v c=0
    · simp [f,g,E,Z c E]
    · have Q : 0<v c := lt_of_le_of_ne (V c) (Ne.symm E)
      change √(p c)*√(v c)*(√(p c)*(x c/√(v c)))=_
      calc
        _ = (√(p c)*√(p c))*((x c/√(v c))*√(v c)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (P c),div_mul_cancel₀ _ (Real.sqrt_pos.mpr Q).ne']
  have F (c : C) : (f c)^2=p c*v c := by
    change (√(p c)*√(v c))^2=_
    rw [mul_pow,Real.sq_sqrt (P c),Real.sq_sqrt (V c)]
  have G (c : C) : (g c)^2=p c*(x c)^2/v c := by
    change (√(p c)*(x c/√(v c)))^2=_
    rw [mul_pow,Real.sq_sqrt (P c),div_pow,Real.sq_sqrt (V c),mul_div_assoc]
  simpa only [T,F,G] using sum_mul_sq_le_sq_mul_sq (univ : Finset C) f g

end FranklV22YZExteriorS5ActualOrientationCauchy
#print axioms FranklV22YZExteriorS5ActualOrientationCauchy.original_orientation_gram_conditional
#print axioms FranklV22YZExteriorS5ActualOrientationCauchy.original_orientation_dispersion_cauchy
