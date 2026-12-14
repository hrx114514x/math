import Suite.FranklV22YZStoppedMinimizer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace FranklV22YZStoppedMinimizer
open Real
noncomputable def regLoss (r θ a α β x : ℝ) :=
    r*log (r/((α-β)*(a-x))) +
    θ*fit a (r/θ) x*log (θ*(a-x+(r/θ)*(1-x))/(α*(a-x))) +
    θ*(1-fit a (r/θ) x)*log (θ*(a-x-(r/θ)*x)/(β*(a-x)))
theorem regLoss_eq (r θ a α β x : ℝ) (hax : a-x ≠ 0) :
    loss r θ a α β (fit a (r/θ) x) x = regLoss r θ a α β x := by
  let b := r/θ
  have hu : fit a b x = x*(a-x+b*(1-x))/(a-x) := by
    unfold fit
    field_simp [hax]
    <;> ring
  have hv : 1-fit a b x = (1-x)*(a-x-b*x)/(a-x) := by
    rw [hu]
    field_simp [hax]
    ring
  unfold loss regLoss term
  change _ + θ*fit a b x*log (θ*fit a b x/(α*x)) + θ*(1-fit a b x)*log (θ*(1-fit a b x)/(β*(1-x))) = _
  congr 1
  · congr 1
    by_cases hx : x = 0
    · simp [hx,fit]
    · have hh : θ*fit a b x/(α*x) = θ*(a-x+b*(1-x))/(α*(a-x)) := by
        rw [hu]
        by_cases hα : α = 0
        · simp [hα]
        · field_simp [hax,hx,hα]; ring
      rw [hh]
  · by_cases hx : 1-x = 0
    · have hx' : x = 1 := by linarith
      simp [hx',fit]
    · have hh : θ*(1-fit a b x)/(β*(1-x)) = θ*(a-x-b*x)/(β*(a-x)) := by
        rw [hv]
        by_cases hβ : β = 0
        · simp [hβ]
        · field_simp [hax,hx,hβ]; ring
      rw [hh]
theorem fitted_loss_continuousOn (r θ a α β : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (hβ : 0 < β) (hαβ : β < α) (ha : 1+r/θ < a) :
    ContinuousOn (fun x => loss r θ a α β (fit a (r/θ) x) x) (Set.Icc 0 1) := by
  intro x hx
  let b := r/θ
  have hb : 0 ≤ b := (div_pos hr hθ).le
  have ha' : 1+b < a := ha
  have hax : 0 < a-x := by linarith [hx.2]
  have hp : 0 < a-x+b*(1-x) := add_pos_of_pos_of_nonneg hax (mul_nonneg hb (sub_nonneg.mpr hx.2))
  have hm : 0 < a-x-b*x := by
    have h := mul_nonneg hb (sub_nonneg.mpr hx.2)
    linarith [hx.2]
  have hα := hβ.trans hαβ
  have e0 := hax.ne'
  have e1 := (mul_pos (sub_pos.mpr hαβ) hax).ne'
  have e2 := (mul_pos hα hax).ne'
  have e3 := (mul_pos hβ hax).ne'
  have hfit : ContinuousAt (fit a b) x := by
    unfold fit
    exact continuousAt_id.add ((by fun_prop : ContinuousAt (fun y : ℝ => b*y*(1-y)) x).div₀ (by fun_prop) e0)
  have h1 : ContinuousAt (fun y : ℝ => r/((α-β)*(a-y))) x := (by fun_prop : ContinuousAt (fun _ : ℝ => r) x).div₀ (by fun_prop) e1
  have h2 : ContinuousAt (fun y : ℝ => θ*(a-y+b*(1-y))/(α*(a-y))) x := (by fun_prop : ContinuousAt (fun y : ℝ => θ*(a-y+b*(1-y))) x).div₀ (by fun_prop) e2
  have h3 : ContinuousAt (fun y : ℝ => θ*(a-y-b*y)/(β*(a-y))) x := (by fun_prop : ContinuousAt (fun y : ℝ => θ*(a-y-b*y)) x).div₀ (by fun_prop) e3
  have h1' := h1.log (div_pos hr (mul_pos (sub_pos.mpr hαβ) hax)).ne'
  have h2' := h2.log (div_pos (mul_pos hθ hp) (mul_pos hα hax)).ne'
  have h3' := h3.log (div_pos (mul_pos hθ hm) (mul_pos hβ hax)).ne'
  have hh : ContinuousAt (regLoss r θ a α β) x := by
    unfold regLoss
    exact (((continuousAt_const.mul h1').add ((continuousAt_const.mul hfit).mul h2')).add
      ((continuousAt_const.mul (continuousAt_const.sub hfit)).mul h3'))
  exact hh.continuousWithinAt.congr (fun y hy =>
    regLoss_eq r θ a α β y (show a-y ≠ 0 by have := hy.2; linarith)) (regLoss_eq r θ a α β x hax.ne')
end FranklV22YZStoppedMinimizer
#print axioms FranklV22YZStoppedMinimizer.regLoss_eq
#print axioms FranklV22YZStoppedMinimizer.fitted_loss_continuousOn
