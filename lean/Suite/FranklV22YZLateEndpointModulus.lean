import Suite.FranklV22YZLateActualHighEdgeMonotone
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateEndpointModulus
open Real Set

noncomputable def primitive (y : ℝ) : ℝ := (1-y)*(1-log (1-y))

theorem primitive_continuous : Continuous primitive := by
  have S : Continuous (fun t : ℝ=>1-t) := continuous_const.sub continuous_id
  have C := FranklV10Coupling.entropyTerm_continuous
  convert S.add (C.comp S) using 1
  funext y
  change (1-y)*(1-log (1-y)) = (1-y)+ -((1-y)*log (1-y))
  ring

theorem primitive_deriv {y : ℝ} (Y : y<1) :
    HasDerivAt primitive (log (1-y)) y := by
  let s := fun t : ℝ=>1-t
  have s0 : 0<1-y := sub_pos.mpr Y
  have D : HasDerivAt s (-1) y := by
    simpa only [zero_sub,id_eq] using (hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)
  have L := D.log s0.ne'
  have W := D.mul ((hasDerivAt_const y (1:ℝ)).sub L)
  convert W using 1
  change log (1-y) = -1*(1-log (1-y))+(1-y)*(0-(-1/(1-y)))
  field_simp [s0.ne'] <;> ring

theorem modulus_lower_at_one {e y l r : ℝ} {f : ℝ→ℝ}
    (E : e≤1) (Y : y∈Icc e 1) (C : ContinuousOn f (Icc e 1))
    (D : ∀ z∈Ioo e 1, ∃ d, HasDerivAt f d z ∧ d≤ -l*log (1-z)+r) :
    f 1-l*primitive y-r*(1-y)≤f y := by
  let g := fun z=>f z+l*primitive z+r*(1-z)
  have Cg : ContinuousOn g (Icc e 1) :=
    (C.add ((continuous_const.mul primitive_continuous).continuousOn)).add
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
  have H (z : ℝ) (Z : z∈Ioo e 1) : ∃ d, HasDerivAt g d z ∧ d≤0 := by
    obtain ⟨d,dd,dh⟩ := D z Z
    have g' :=
      (dd.add ((primitive_deriv Z.2).const_mul l)).add
        (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).const_mul r)
    refine ⟨d+l*log (1-z)+r*(0-1),g',?_⟩
    linarith
  have A : AntitoneOn g (Icc e 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) Cg
    · intro z Z
      rw [interior_Icc] at Z
      obtain ⟨d,h,_⟩ := H z Z
      exact h.differentiableAt.differentiableWithinAt
    · intro z Z
      rw [interior_Icc] at Z
      obtain ⟨d,h,p⟩ := H z Z
      rwa [h.deriv]
  have T := A Y ⟨E,le_rfl⟩ Y.2
  have Z : primitive 1=0 := by simp [primitive]
  change f 1+l*primitive 1+r*(1-1)≤f y+l*primitive y+r*(1-y) at T
  rw [Z] at T
  linarith

theorem primitive_closed_top_le {y : ℝ} (Y : y∈Icc (0.999:ℝ) 1) :
    primitive y≤(0.008:ℝ) := by
  have A : AntitoneOn primitive (Icc (0.999:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) primitive_continuous.continuousOn
    · intro t T
      rw [interior_Icc] at T
      exact (primitive_deriv T.2).differentiableAt.differentiableWithinAt
    · intro t T
      rw [interior_Icc] at T
      rw [(primitive_deriv T.2).deriv]
      exact log_nonpos (sub_pos.mpr T.2).le (by linarith [T.1])
  have E := A (left_mem_Icc.mpr (by norm_num : (0.999:ℝ)≤1)) Y Y.1
  apply E.trans
  have L := log_le_log (by norm_num : (0:ℝ)<1000) (by norm_num : (1000:ℝ)≤2^10)
  rw [log_pow] at L
  norm_num at L
  have T : log (1-(0.999:ℝ))≥ -7 := by
    rw [show (1-(0.999:ℝ))=(1000:ℝ)⁻¹ by norm_num,log_inv]
    linarith only [L,log_two_lt_d9]
  unfold primitive
  norm_num at T ⊢
  linarith

end FranklV22YZLateEndpointModulus
#print axioms FranklV22YZLateEndpointModulus.modulus_lower_at_one
#print axioms FranklV22YZLateEndpointModulus.primitive_closed_top_le

