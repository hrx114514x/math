import Suite.PrattResumeAffineIncidence

namespace Pratt
noncomputable section

private theorem nat_succ_le_two_pow (j : ℕ) : j+1 ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

/-- A uniform choice of the small moment parameter works for every
    continuation length j in the bounded-first attachment argument. -/
theorem pratt_attach_bounded_exponent (F E C θ : ℝ) (j k : ℕ)
    (hF : 1≤F) (hE : 1≤E) (hC : 1≤C) (hθ : 0≤θ) (hθ₁ : θ≤1)
    (hSmall : (2048*F*E*C)*θ≤Real.exp (-2)) :
    (512*(F*E^j)*C^(j+1)*((j+1:ℕ):ℝ)^2)^k *
      θ^((j+1)*k+1) ≤ Real.exp (-2*(((j+1)*k:ℕ):ℝ)) := by
  let D := 2048*F*E*C
  have hD : 0≤D := by unfold D; positivity
  have hj : ((j+1:ℕ):ℝ)^2≤(4:ℝ)^j := by
    have H : ((j+1:ℕ):ℝ)≤(2:ℝ)^j := by exact_mod_cast nat_succ_le_two_pow j
    refine (pow_le_pow_left₀ (by positivity) H 2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hF' : 512*F≤(512*F)^(j+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤512*F by linarith)
      (show 1 ≤ j+1 by omega)
  have hE' : E^j≤E^(j+1) := pow_le_pow_right₀ hE (by omega)
  have h4' : (4:ℝ)^j≤4^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBase : 512*(F*E^j)*C^(j+1)*((j+1:ℕ):ℝ)^2≤D^(j+1) := by
    calc
      _ = (((512*F)*E^j)*C^(j+1))*((j+1:ℕ):ℝ)^2 := by ring
      _ ≤ ((((512*F)^(j+1))*E^(j+1))*C^(j+1))*(4:ℝ)^(j+1) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul hF' hE' (by positivity) (by positivity)) (by positivity)
        · exact hj.trans h4'
        · positivity
        · positivity
      _ = _ := by unfold D; rw [←mul_pow,←mul_pow,←mul_pow]; congr 1; ring
  have hGrow := pow_le_pow_left₀
    (show 0≤512*(F*E^j)*C^(j+1)*((j+1:ℕ):ℝ)^2 by positivity) hBase k
  let s := (j+1)*k
  calc
    _ ≤ (D^(j+1))^k*θ^(s+1) := mul_le_mul_of_nonneg_right hGrow (pow_nonneg hθ _)
    _ = ((D*θ)^s)*θ := by
      rw [← pow_mul]
      change D^s*θ^(s+1)=(D*θ)^s*θ
      rw [show (D*θ)^s=D^s*θ^s from mul_pow _ _ _,pow_succ θ s]
      ring
    _ ≤ (Real.exp (-2))^s*1 := by
      exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hD hθ) hSmall _) hθ₁ hθ (by positivity)
    _ = _ := by rw [mul_one,←Real.exp_nat_mul,mul_comm]

#print axioms pratt_attach_bounded_exponent
end
end Pratt
