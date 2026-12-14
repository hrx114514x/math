import Suite.PrattResumePressureExactVariational

namespace Pratt
noncomputable section

def pressureForestRate (m : ℝ) : ℝ := m*(1-Real.log m)

def pressurePrimal (c T m : ℝ) : ℝ := pressureForestRate m-T*(c-m)

theorem pressureForestRate_tangent {m u : ℝ} (hm : 0<m) (hu : 0<u) :
    pressureForestRate m≤pressureForestRate u-Real.log u*(m-u) := by
  have H := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hu hm)) hm.le
  rw [Real.log_div hu.ne' hm.ne'] at H
  have e : m*(u/m-1)=u-m := by field_simp <;> ring
  rw [e] at H
  unfold pressureForestRate
  nlinarith only [H]

/-- Literal maximization of the source primal transfer exponent over 0<m≤c. -/
theorem pressurePrimal_argmax (c T : ℝ) (hc : 0<c) :
    IsGreatest (pressurePrimal c T '' Set.Ioc 0 c)
      (pressurePrimal c T (min c (Real.exp T))) := by
  let u := min c (Real.exp T)
  have up : 0<u := lt_min hc (Real.exp_pos _)
  refine ⟨⟨u,⟨up,min_le_left _ _⟩,rfl⟩,?_⟩
  rintro z ⟨m,hm,rfl⟩
  have E := pressureForestRate_tangent hm.1 up
  change pressurePrimal c T m≤pressurePrimal c T u
  unfold pressurePrimal
  by_cases h : c≤Real.exp T
  · have he : u=c := min_eq_left h
    have lg : Real.log c≤T := by
      have H := Real.log_le_log hc h
      rwa [Real.log_exp] at H
    rw [he] at E ⊢
    have H := mul_nonneg (sub_nonneg.mpr lg) (sub_nonneg.mpr hm.2)
    nlinarith only [E,H]
  · have he : u=Real.exp T := min_eq_right (le_of_lt (lt_of_not_ge h))
    rw [he,Real.log_exp] at E
    rw [he]
    linarith only [E]

/-- The exact clipped dual and primal have opposite value for c≥1.
In particular the two independently derived rates use the same cutoff. -/
theorem pressure_primal_dual_finite (c T : ℝ) (hc : 1≤c) (hT : 0≤T) :
    min 0 (sSup (pressurePrimal c T '' Set.Ioc 0 c)) =
      -pressureDualPos c T := by
  have cp : 0<c := by linarith
  rw [(pressurePrimal_argmax c T cp).csSup_eq,pressureDual_finite_value c T hc hT]
  have negmax (u : ℝ) : min 0 (-u)= -(max 0 u) := by
    by_cases h : 0≤u
    · rw [min_eq_right (neg_nonpos.mpr h),max_eq_right h]
    · rw [min_eq_left (neg_nonneg.mpr (le_of_not_ge h)),max_eq_left (le_of_not_ge h),neg_zero]
  have A : min 0 (-(c*Real.log c-c))= -(max 0 (c*Real.log c-c)) := by
    exact negmax _
  have B : min 0 (-(c*T-Real.exp T))= -(max 0 (c*T-Real.exp T)) := by
    exact negmax _
  by_cases h : Real.log c≤T
  · have e : c≤Real.exp T := by simpa only [Real.exp_log cp] using Real.exp_le_exp.mpr h
    rw [if_pos h,min_eq_left e]
    have E : pressurePrimal c T c= -(c*Real.log c-c) := by unfold pressurePrimal pressureForestRate; ring
    rw [E]
    exact A
  · rw [if_neg h,min_eq_right ((Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge h))).trans_eq
      (Real.exp_log cp))]
    have E : pressurePrimal c T (Real.exp T)= -(c*T-Real.exp T) := by
      unfold pressurePrimal pressureForestRate
      rw [Real.log_exp]
      ring
    rw [E]
    exact B

#print axioms pressurePrimal_argmax
#print axioms pressure_primal_dual_finite
end
end Pratt
