import Suite.FranklV22YZS7Net
namespace FranklV22YZS7MixSupport
open Real Finset FranklV22YZS7Net
theorem unit_covector (p q X Y : ℝ) (hn : p^2+q^2=1) :
    p*X+q*Y≤sqrt (X^2+Y^2) := by
  apply le_sqrt_of_sq_le
  have Q := sq_nonneg (q*X-p*Y)
  linear_combination Q + (X^2+Y^2)*hn
theorem exact_perspective_support (U V a b z : ℝ)
    (hU : 0≤U) (hv : 0≤V) (ha : a<1) (hb : sqrt (1-a)≤b)
    (hz : z∈Set.Icc (0:ℝ) 1) :
    d₁ z/b*U+d₂ z*V≤sqrt (V^2+U^2/(1-a)) := by
  have R : 0<sqrt (1-a) := sqrt_pos.2 (by linarith)
  have D : 0≤d₁ z := div_nonneg (by nlinarith [hz.1,hz.2,mul_nonneg hz.1 (sub_nonneg.2 hz.2)]) (by positivity)
  have X := div_le_div_of_nonneg_left (mul_nonneg D hU) R hb
  have Y := unit_covector (d₁ z) (d₂ z) (U/sqrt (1-a)) V (unit_dir z)
  have Q : sqrt ((U/sqrt (1-a))^2+V^2)=sqrt (V^2+U^2/(1-a)) := by
    rw [div_pow,sq_sqrt (by linarith : 0≤1-a),add_comm]
  rw [Q] at Y
  have E : d₁ z/b*U≤d₁ z*(U/sqrt (1-a)) := by
    convert X using 1 <;> ring
  linarith only [E,Y]

theorem weights_preserve_support {I : Type*} [Fintype I] (w p q : I→ℝ) (U V S : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (h : ∀ i,p i*U+q i*V≤S) :
    (∑ i,w i*p i)*U+(∑ i,w i*q i)*V≤S := by
  have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => mul_le_mul_of_nonneg_left (h i) (hw i))
  simp_rw [mul_add, ←mul_assoc,sum_add_distrib, ←sum_mul] at H
  rwa [hW,one_mul] at H
#print axioms exact_perspective_support
#print axioms weights_preserve_support
end FranklV22YZS7MixSupport
