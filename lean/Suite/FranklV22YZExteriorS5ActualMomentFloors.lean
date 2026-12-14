import Suite.FranklV22YZExteriorS5ActualOrientationMoments

namespace FranklV22YZExteriorS5ActualOrientationMoments
open Finset Set Real FranklV22YZExteriorS5ActualLowArityPower
open scoped BigOperators
open Classical
variable {R : Type*} [Fintype R]

/-- All three original Hölder moments after converting the integrands.
No positive v is required on individual positive-weight sites. -/
theorem actual_S5_low_arity_moment_floors
    (w s g : R→ℝ) (W : ∀ r,0≤w r)
    (S : ∀ r,s r∈Icc (0:ℝ) 1) (G : ∀ r,0≤g r) (SG : ∀ r,2*g r≤s r)
    (Q : 0<∑ r,w r*(1-s r+2*g r)) :
    let p := ∑ r,w r
    let B := ∑ r,w r*g r
    let V := ∑ r,w r*(1-s r+2*g r)
    B^2/V ≤ ∑ r,w r*(s r/2)*g r ∧
    B^3/V^2 ≤ ∑ r,w r*(s r/2)^2*g r ∧
    B^3/(p*V) ≤ ∑ r,w r*(s r/2)*(g r)^2 := by
  dsimp only
  let v := fun r=>1-s r+2*g r
  let p := ∑ r,w r
  let B := ∑ r,w r*g r
  let V := ∑ r,w r*v r
  change 0<V at Q
  have VI (r : R) : v r∈Icc (0:ℝ) 1 := (original_orientation_scalar_fill (S r) (G r) (SG r)).1
  have Z (r : R) : v r=0→g r=0 := (original_orientation_scalar_fill (S r) (G r) (SG r)).2.2
  have P : 0<p := Q.trans_le (sum_le_sum fun r _=>mul_le_of_le_one_right (W r) (VI r).2)
  have T (r : R) : (g r)^2/v r≤s r/2*g r := by
    have H := orientation_integrand_power_lower (S r) (G r) (SG r) (j:=2) (d:=1) (by decide)
    simp only [Nat.reduceSub,pow_one] at H
    change (2:ℝ)*(g r)^2/v r≤s r*g r at H
    rw [mul_div_assoc] at H
    nlinarith only [H]
  have L (r : R) : (g r)^3/(v r)^2≤(s r/2)^2*g r := by
    have H := orientation_integrand_power_lower (S r) (G r) (SG r) (j:=3) (d:=1) (by decide)
    simp only [Nat.reduceSub,pow_one] at H
    change (2:ℝ)^2*(g r)^3/(v r)^2≤(s r)^2*g r at H
    rw [mul_div_assoc] at H
    nlinarith only [H]
  have K (r : R) : (g r)^3/v r≤s r/2*(g r)^2 := by
    have H := orientation_integrand_power_lower (S r) (G r) (SG r) (j:=3) (d:=2) (by decide)
    simp only [Nat.reduceSub,pow_one] at H
    change (2:ℝ)*(g r)^3/v r≤s r*(g r)^2 at H
    rw [mul_div_assoc] at H
    nlinarith only [H]
  have A := (div_le_iff₀ Q).2 (actual_S5_power_two w g v W G (fun r=>(VI r).1) Z)
  have C := (div_le_iff₀ (pow_pos Q 2)).2 (actual_S5_power_three_d1 w g v W G (fun r=>(VI r).1) Z Q)
  have D := (div_le_iff₀ (mul_pos P Q)).2 (actual_S5_power_three_d2 w g v W G VI Z Q)
  refine ⟨A.trans ?_,C.trans ?_,D.trans ?_⟩ <;> apply sum_le_sum <;> intro r _
  · simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left (T r) (W r)
  · simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left (L r) (W r)
  · simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left (K r) (W r)

end FranklV22YZExteriorS5ActualOrientationMoments
#print axioms FranklV22YZExteriorS5ActualOrientationMoments.actual_S5_low_arity_moment_floors
