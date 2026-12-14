import Suite.PrattV14MomentExponentAbsorption

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000

/-- Explicit comparison turning the verified finite moment expression
    into Q exp(-H), once the exact denominator pattern has the stated
    O(k u w²) bound. All remaining factors are carried through here. -/
theorem pratt_normalized_moment_exp_bound
    (ℓ v H C₀ P Z : ℝ) (k : ℕ)
    (hℓ : 0<ℓ) (hU : 1≤Real.log ℓ) (hC : 0≤C₀) (hCmax : C₀≤2*ℓ)
    (hZ : 0<Z) (hZcut : (4*(k:ℝ))*Real.log Z≤ℓ/2)
    (hP : 0≤P) (A : ℝ) (hA : 0≤A)
    (hPat : P≤Real.exp (A*(k:ℝ)*Real.log ℓ*(1+Real.log (v/Real.log ℓ))^2))
    (hSlope : (512*(A+10))^2≤v/Real.log ℓ) (hSlope1 : 1≤v/Real.log ℓ)
    (hEnd : 6*(k:ℝ)*Real.log ℓ≤ℓ/4) (hH : H≤ℓ/4)
    (hkv : 32*H≤(k:ℝ)*v) :
    (Real.exp ℓ * (C₀^(2*k)*((3*Real.exp v)^(2*k)/(Real.sqrt (Real.exp (v/8)))^k))*P +
      Z^(4*k)*(C₀*Real.exp v)^(2*k)) / (Real.exp v/ℓ)^(2*k) ≤
      2*Real.exp ℓ*Real.exp (-H) := by
  let U := Real.log ℓ
  let w := 1+Real.log (v/U)
  let M := Real.exp v
  let A₀ := A*(k:ℝ)*U*w^2
  let s := Real.sqrt (Real.exp (v/8))
  have hM : 0<M := Real.exp_pos _
  have hs : 0<s := by dsimp [s]; positivity
  have hS : s=Real.exp (v/16) := by
    unfold s
    have H : Real.exp (v/8)=(Real.exp (v/16))^2 := by
      rw [pow_two,← Real.exp_add]; congr 1; ring
    rw [H,Real.sqrt_sq (Real.exp_pos _).le]
  have h2 : (2:ℝ)≤Real.exp U := by
    rw [show U=Real.log ℓ from rfl,Real.exp_log hℓ]
    have H := Real.exp_le_exp.mpr hU
    rw [Real.exp_log hℓ] at H
    exact (by
      have HR := Real.add_one_le_exp (1:ℝ)
      norm_num at HR
      exact HR.trans H)
  have h6 : (6:ℝ)≤Real.exp (3*U) := by
    rw [show 3*U=(3:ℕ)*U by norm_num,Real.exp_nat_mul]
    have H := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) h2 3
    norm_num at H
    linarith
  have hcoef : C₀*ℓ≤Real.exp (3*U) := by
    have H := mul_le_mul_of_nonneg_right hCmax hℓ.le
    have HE : (2*ℓ)*ℓ≤Real.exp (3*U) := by
      have H₁ := mul_le_mul_of_nonneg_right h2 (show 0≤ℓ^2 by positivity)
      rw [show Real.exp U=ℓ from Real.exp_log hℓ] at H₁
      rw [show 3*U=(3:ℕ)*U by norm_num,Real.exp_nat_mul,show Real.exp U=ℓ from Real.exp_log hℓ]
      nlinarith
    exact H.trans HE
  have hcoef3 : 3*C₀*ℓ≤Real.exp (5*U) := by
    have H := mul_le_mul_of_nonneg_right hCmax (show 0≤3*ℓ by positivity)
    have HE : Real.exp (5*U)=Real.exp (3*U)*ℓ^2 := by
      rw [show 5*U=3*U+(2:ℕ)*U by norm_num; ring,Real.exp_add,
        Real.exp_nat_mul,show Real.exp U=ℓ from Real.exp_log hℓ]
    rw [HE]
    have HM := mul_le_mul_of_nonneg_right h6 (show 0≤ℓ^2 by positivity)
    nlinarith
  have Hcoef : (C₀*ℓ)^(2*k)≤Real.exp (6*(k:ℝ)*U) := by
    have H := pow_le_pow_left₀ (by positivity : 0≤C₀*ℓ) hcoef (2*k)
    rw [← Real.exp_nat_mul] at H
    convert H using 2
    push_cast
    ring
  have Hcoef3 : (3*C₀*ℓ)^(2*k)≤Real.exp (10*(k:ℝ)*U) := by
    have H := pow_le_pow_left₀ (by positivity : 0≤3*C₀*ℓ) hcoef3 (2*k)
    rw [← Real.exp_nat_mul] at H
    convert H using 2
    push_cast
    ring
  have HZ : Z^(4*k)≤Real.exp (ℓ/2) := by
    rw [← Real.exp_log hZ,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hZcut
  have HE : (C₀*M)^(2*k)/(M/ℓ)^(2*k)=(C₀*ℓ)^(2*k) := by
    rw [← div_pow]
    congr 1
    field_simp [hM.ne',hℓ.ne'] <;> ring
  have HH : (C₀^(2*k)*((3*M)^(2*k)/s^k))/(M/ℓ)^(2*k)=(3*C₀*ℓ)^(2*k)/s^k := by
    rw [← mul_div_assoc,← mul_pow,div_div, mul_comm (s^k),← div_div,← div_pow]
    congr 2
    field_simp [hM.ne',hℓ.ne'] <;> ring
  have Hpat : P≤Real.exp A₀ := hPat
  have Habs : 10*(k:ℝ)*U+A₀≤(k:ℝ)*v/32 := by
    have hUL : 0<U := by dsimp [U]; linarith
    have hW1 : 1≤w := by
      dsimp [w]
      have H := Real.log_nonneg hSlope1
      linarith
    have H := pratt_moment_absorb_log_cost v U (A+10) hUL (by linarith) hSlope hSlope1
    have H2 := mul_le_mul_of_nonneg_left H (show 0≤(k:ℝ) by positivity)
    change (k:ℝ)*((A+10)*U*w^2)≤(k:ℝ)*(v/32) at H2
    have H3 := mul_le_mul_of_nonneg_left (show 1≤w^2 by nlinarith) (show 0≤10*(k:ℝ)*U by positivity)
    calc
      _ ≤ 10*(k:ℝ)*U*w^2+A₀ := add_le_add_right (by simpa using H3) _
      _ = (k:ℝ)*((A+10)*U*w^2) := by dsimp [A₀]; ring
      _ ≤ _ := by simpa [mul_div_assoc] using H2
  change (Real.exp ℓ * (C₀^(2*k)*((3*M)^(2*k)/s^k))*P+
    Z^(4*k)*(C₀*M)^(2*k))/(M/ℓ)^(2*k)≤_
  rw [add_div]
  have HG :
      Real.exp ℓ * (C₀^(2*k)*((3*M)^(2*k)/s^k))*P/(M/ℓ)^(2*k) =
        Real.exp ℓ* ((3*C₀*ℓ)^(2*k)/s^k)*P := by
    rw [← HH]
    ring
  have HE' : Z^(4*k)*(C₀*M)^(2*k)/(M/ℓ)^(2*k)=Z^(4*k)*(C₀*ℓ)^(2*k) := by
    rw [mul_div_assoc,HE]
  rw [HG,HE']
  have hMain :
      Real.exp ℓ*((3*C₀*ℓ)^(2*k)/s^k)*P ≤
        Real.exp ℓ*Real.exp (-(k:ℝ)*v/16+(10*(k:ℝ)*U+A₀)) := by
    have HR : ((3*C₀*ℓ)^(2*k)/s^k) ≤ Real.exp (10*(k:ℝ)*U)/s^k :=
      div_le_div_of_nonneg_right Hcoef3 (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left HR (Real.exp_pos _).le) Hpat
      hP (by positivity)).trans_eq ?_
    rw [hS,← Real.exp_nat_mul,← Real.exp_sub,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hError :
      Z^(4*k)*(C₀*ℓ)^(2*k) ≤Real.exp (ℓ/2+6*(k:ℝ)*U) := by
    rw [Real.exp_add]
    exact mul_le_mul HZ Hcoef (by positivity) (Real.exp_pos _).le
  exact (add_le_add hMain hError).trans
    (pratt_exception_two_exp_terms _ ℓ H v k rfl hH hkv _ _ Habs hEnd)

#print axioms pratt_normalized_moment_exp_bound
end
end Pratt
