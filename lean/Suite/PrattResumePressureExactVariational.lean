import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Pratt
noncomputable section

def pressureDual (c t : ℝ) : ℝ := c*t-Real.exp t

def pressureDualPos (c T : ℝ) : ℝ :=
  max 0 (sSup (pressureDual c '' Set.Icc 0 T))

private theorem exp_tangent (x y : ℝ) :
    Real.exp y * (1+(x-y)) ≤ Real.exp x := by
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add,show y+(x-y)=x by ring] at H
  simpa only [add_comm (x-y) 1] using H

/-- The untruncated rate is optimized at log c (when c≥1). -/
theorem pressureDual_max_log {c : ℝ} (hc : 0<c) :
    ∀ t : ℝ, pressureDual c t ≤ pressureDual c (Real.log c) := by
  intro t
  have H := exp_tangent t (Real.log c)
  rw [Real.exp_log hc] at H
  unfold pressureDual
  rw [Real.exp_log hc]
  linarith

/-- The exact finite-endpoint optimizer for the source's dual upper-tail
rate when c≥1. The endpoint is min(λ,log c), not an assumed maximizer. -/
theorem pressureDual_clipped_argmax (c T : ℝ) (hc : 1≤c) (hT : 0≤T) :
    IsGreatest (pressureDual c '' Set.Icc 0 T)
      (pressureDual c (min T (Real.log c))) := by
  have hl : 0≤Real.log c := Real.log_nonneg hc
  have cp : 0<c := by linarith
  refine ⟨⟨_,⟨le_min hT hl,min_le_left _ _⟩,rfl⟩,?_⟩
  rintro z ⟨t,ht,rfl⟩
  by_cases e : Real.log c≤T
  · rw [min_eq_right e]
    exact pressureDual_max_log cp t
  · rw [min_eq_left (le_of_lt (lt_of_not_ge e))]
    have H := exp_tangent t T
    have he : Real.exp T≤c := (Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge e))).trans_eq (Real.exp_log cp)
    have d := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht.2)
    unfold pressureDual
    linarith

theorem pressureDual_finite_value (c T : ℝ) (hc : 1≤c) (hT : 0≤T) :
    pressureDualPos c T =
      if Real.log c≤T then max 0 (c*Real.log c-c)
      else max 0 (c*T-Real.exp T) := by
  unfold pressureDualPos
  rw [(pressureDual_clipped_argmax c T hc hT).csSup_eq]
  by_cases h : Real.log c≤T
  · simp only [h, if_true, min_eq_right h, pressureDual, Real.exp_log (by linarith : 0<c)]
  · simp only [h, if_false, min_eq_left (le_of_lt (lt_of_not_ge h)), pressureDual]

/-- For λ≥1 the exact sign switch of I(c) is c=e. -/
theorem pressureDual_large_cut_sign (c T : ℝ) (hT : 1≤T) :
    (∃ t∈Set.Icc (0:ℝ) T, 0<pressureDual c t) ↔ Real.exp 1<c := by
  constructor
  · rintro ⟨t,ht,hr⟩
    by_contra! hc
    have d := mul_le_mul_of_nonneg_right hc ht.1
    have et := exp_tangent t 1
    have E : Real.exp 1 * (1+(t-1)) = Real.exp 1*t := by ring
    rw [E] at et
    unfold pressureDual at hr
    linarith
  · intro hc
    exact ⟨1,⟨zero_le_one,hT⟩,by simpa [pressureDual] using sub_pos.mpr hc⟩

/-- For 0<λ≤1 the exact sign switch of I(c) is c=e^λ/λ. -/
theorem pressureDual_small_cut_sign (c T : ℝ) (hT : 0<T) (hT1 : T≤1) :
    (∃ t∈Set.Icc (0:ℝ) T, 0<pressureDual c t) ↔ Real.exp T/T<c := by
  constructor
  · rintro ⟨t,ht,hr⟩
    by_contra! hc
    have hc' : c*T≤Real.exp T := (le_div_iff₀ hT).mp hc
    have h₁ := mul_le_mul_of_nonneg_right hc' ht.1
    have h₂ := exp_tangent t T
    have h₃ := mul_le_mul_of_nonneg_left h₂ hT.le
    have h₄ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hT1)
    have h₅ := mul_nonneg (Real.exp_pos T).le h₄
    have h₆ := mul_pos hr hT
    unfold pressureDual at h₆
    nlinarith only [h₁,h₃,h₅,h₆]
  · intro hc
    exact ⟨T,⟨hT.le,le_rfl⟩,sub_pos.mpr ((div_lt_iff₀ hT).mp hc)⟩

theorem pressureDual_zero_cut (c : ℝ) : pressureDualPos c 0=0 := by
  have e : Set.Icc (0:ℝ) 0={0} := Set.Icc_self 0
  simp [pressureDualPos, e,pressureDual]

#print axioms pressureDual_finite_value
#print axioms pressureDual_large_cut_sign
#print axioms pressureDual_small_cut_sign

end
end Pratt
