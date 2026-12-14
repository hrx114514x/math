import Suite.FranklV22ShiftKernelJensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.MeanValue

namespace FranklV22ShiftKernelTail
open Set Real FranklV22ShiftKernelJensen

noncomputable def K' (k z : ℝ) := log (1-z)-log z-k

theorem K_derive {k z : ℝ} (hz : 0<z) (hz1 : z<1) :
    HasDerivAt (kfun k) (K' k z) z := by
  have hf : FranklV22ShiftEntropyConcave.h = binEntropy := by
    ext u
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold FranklV22ShiftEntropyConcave.h negMulLog
    ring
  unfold kfun K'
  rw [hf]
  convert (hasDerivAt_binEntropy hz.ne' (ne_of_lt hz1)).sub
    ((hasDerivAt_id z).const_mul k) using 1
  ring

theorem K_continuous (k : ℝ) : Continuous (kfun k) := by
  unfold kfun
  have hf : FranklV22ShiftEntropyConcave.h = binEntropy := by
    ext u
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold FranklV22ShiftEntropyConcave.h negMulLog
    ring
  rw [hf]
  exact binEntropy_continuous.sub (continuous_const.mul continuous_id)

theorem K'_antitone (k : ℝ) : AntitoneOn (K' k) (Ioo 0 1) := by
  intro u hu v hv huv
  unfold K'
  have h1 := log_le_log (sub_pos.mpr hv.2) (sub_le_sub_left huv 1)
  have h2 := log_le_log hu.1 huv
  linarith

noncomputable def defect (k x y : ℝ) := kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y)

/-- Actual SHIFT entropy cross-defect decreases across the upper branch.
The slope assumption at the join is what the larger-root condition needs. -/
theorem actual_tail {k x y₀ : ℝ} (hx : 0<x) (hy₀ : x≤y₀) (h1 : y₀<1)
    (hslope : K' k (y₀*y₀)≤0) :
    AntitoneOn (defect k x) (Icc y₀ 1) := by
  have hc : Continuous (defect k x) :=
    ((continuous_const.add ((K_continuous k).comp (continuous_id.mul continuous_id))).sub
      (continuous_const.mul ((K_continuous k).comp (continuous_const.mul continuous_id))))
  have hd (y : ℝ) (hy : y∈Ioo y₀ 1) :
      HasDerivAt (defect k x) (2*y*K' k (y*y)-2*x*K' k (x*y)) y := by
    have hyy : 0<y := hx.trans_le (hy₀.trans hy.1.le)
    have h1' : x<1 := hy₀.trans_lt h1
    have hsq : y*y<1 := by nlinarith [mul_pos hyy (sub_pos.mpr hy.2)]
    have hxy : x*y<1 := by nlinarith [mul_pos hyy (sub_pos.mpr h1')]
    have hY : HasDerivAt (fun z : ℝ => z*z) (2*y) y := by
      convert (hasDerivAt_id y).mul (hasDerivAt_id y) using 1
      simp only [id_eq,one_mul,mul_one]
      ring
    have hX : HasDerivAt (fun z : ℝ => x*z) x y := by
      simpa using (hasDerivAt_id y).const_mul x
    have hyy' := (K_derive (k := k) (mul_pos hyy hyy) hsq).comp (h := fun z : ℝ => z*z) y hY
    have hxy' := (K_derive (k := k) (mul_pos hx hyy) hxy).comp (h := fun z : ℝ => x*z) y hX
    convert ((hasDerivAt_const y (kfun k (x*x))).add hyy').sub (hxy'.const_mul 2) using 1
    simp only [id_eq,one_mul,mul_one,zero_add]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc y₀ 1) hc.continuousOn
  · intro y hy
    rw [interior_Icc] at hy
    exact (hd y hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hd y hy).deriv]
    have hyp : 0<y := hx.trans_le (hy₀.trans hy.1.le)
    have h0p : 0<y₀ := hx.trans_le hy₀
    have hx1 : x<1 := hy₀.trans_lt h1
    have hsq0 : y₀*y₀<1 := by nlinarith [mul_pos h0p (sub_pos.mpr h1)]
    have hsq : y*y<1 := by nlinarith [mul_pos hyp (sub_pos.mpr hy.2)]
    have hxy : x*y<1 := by nlinarith [mul_pos hyp (sub_pos.mpr hx1)]
    have hO : K' k (y*y)≤K' k (y₀*y₀) :=
      K'_antitone k ⟨mul_pos h0p h0p,hsq0⟩ ⟨mul_pos hyp hyp,hsq⟩ (by
        nlinarith [mul_pos (sub_pos.mpr hy.1) (add_pos hyp h0p)])
    have hs : K' k (y*y)≤0 := hO.trans hslope
    have hT : K' k (y*y)≤K' k (x*y) :=
      K'_antitone k ⟨mul_pos hx hyp,hxy⟩ ⟨mul_pos hyp hyp,hsq⟩
        (mul_le_mul_of_nonneg_right (hy₀.trans hy.1.le) hyp.le)
    have hb : y*K' k (y*y)≤x*K' k (x*y) :=
      (mul_le_mul_of_nonpos_right (hy₀.trans hy.1.le) hs).trans
        (mul_le_mul_of_nonneg_left hT hx.le)
    linarith only [hb]

end FranklV22ShiftKernelTail
#print axioms FranklV22ShiftKernelTail.actual_tail
