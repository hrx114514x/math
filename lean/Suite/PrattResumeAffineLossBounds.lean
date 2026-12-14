import Suite.PrattResumeAffineScales
import Suite.PrattResumeDiscriminantBound

namespace Pratt
noncomputable section
set_option maxHeartbeats 850000

/-- With the actual floor(log Q)^6 sieve cutoff, a discriminant of
    logarithmic size O((log Q)^5) has uniformly bounded exceptional loss. -/
theorem pratt_affine_beta_le_one (L : ℝ) (hL : 20≤L) (hU : 2≤Real.log L)
    (D : ℕ) (hDL : Real.log (D:ℝ)≤10*L^5) :
    Real.log (D:ℝ)/((⌊L^6⌋₊:ℕ)*Real.log (⌊L^6⌋₊:ℕ))≤1 := by
  let Y := ⌊L^6⌋₊
  have hL0 : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hL6 : 20≤L^6 := hL.trans (by
    calc
      L=L^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by decide))
  have H := Nat.lt_floor_add_one (L^6)
  have hYhalf : L^6/2≤(Y:ℝ) := by linarith
  have hY0 : (0:ℝ)<Y := (by positivity : 0<L^6/2).trans_le hYhalf
  have Hlog := Real.log_le_log (show 0<L^6/2 by positivity) hYhalf
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at Hlog
  norm_num at Hlog
  have hlog2 : Real.log 2≤1 := by
    have HH := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    linarith
  have hYlog : 1≤Real.log (Y:ℝ) := by linarith
  change Real.log (D:ℝ)/((Y:ℝ)*Real.log (Y:ℝ))≤1
  apply (div_le_iff₀ (mul_pos hY0 (by linarith))).mpr
  rw [one_mul]
  have hYp := mul_le_mul_of_nonneg_left hYlog hY0.le
  have HL := mul_le_mul_of_nonneg_right (show (20:ℝ)≤L by assumption) (show 0≤L^5 by positivity)
  rw [← pow_succ'] at HL
  nlinarith

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem pratt_affine_discriminant_scale (L : ℝ) (hL : 1≤L) (hk : (Fintype.card J:ℝ)≤L)
    (R : ℕ) (hR : 0<R) (hRL : Real.log (R:ℝ)≤L/8)
    (a b : J→ℕ) (ha : ∀ i,0<a i)
    (hd : ∀ i j,i≠j → a i*b j≠a j*b i)
    (hCoeff : ∀ i,(a i:ℝ)≤Real.exp (L^3) ∧ (b i:ℝ)≤Real.exp (L^3)) :
    Real.log ((R*prattAffineDiscriminant a b:ℕ):ℝ)≤10*L^5 := by
  let k := (Fintype.card J:ℝ)
  have hK : 0≤k := by unfold k; positivity
  have hLp : 0<L := by linarith
  have hW : 1≤Real.exp (L^3) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have H := pratt_affine_discriminant_log_le a b ha hd (Real.exp (L^3)) hW hCoeff
  rw [Real.log_exp] at H
  have hlog2 : Real.log 2≤1 := by
    have HH := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    linarith
  have hL3 : 1≤L^3 := one_le_pow₀ hL
  have hB : Real.log 2+2*L^3≤3*L^3 := by linarith
  have hG : k^2*(Real.log 2+2*L^3)≤L^2*(3*L^3) := by
    apply mul_le_mul (pow_le_pow_left₀ hK hk _) hB _ (by positivity)
    exact add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hA : k*L^3≤L^4 := by
    have HG := mul_le_mul_of_nonneg_right hk (show 0≤L^3 by positivity)
    convert HG using 1 <;> ring
  have hL4 : L^4≤L^5 := pow_le_pow_right₀ hL (by decide)
  have hL5 : L≤L^5 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1≤5)
  have hR1 : (0:ℝ)<R := by exact_mod_cast hR
  have hp : (0:ℝ)<prattAffineDiscriminant a b := by exact_mod_cast prattAffineDiscriminant_pos a b ha hd
  rw [Nat.cast_mul,Real.log_mul hR1.ne' hp.ne']
  change Real.log (prattAffineDiscriminant a b:ℝ)≤k*L^3+k^2*(Real.log 2+2*L^3) at H
  nlinarith only [H,hG,hA,hL4,hL5,hRL,hLp]

#print axioms pratt_affine_beta_le_one
#print axioms pratt_affine_discriminant_scale
end
end Pratt
