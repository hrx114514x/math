import Suite.FranklV22YZB18CountConvexity

namespace FranklV22YZB18CountConvexity
open Real Set
open FranklV10MaskedCurvature
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZB18SlopePrice (Da)

theorem original_W_quadratic_support {p ell τ t : ℝ} (P : p∈Ico (0:ℝ) 1)
    (U : τ∈Ioo (0:ℝ) (1-p)) (T : t∈Icc (0:ℝ) (1-p)) :
    W ell p τ+deriv (W ell p) τ*(t-τ)+2*Da*((t-τ)^2/(1-p)) ≤ W ell p t := by
  let k := 2*Da/(1-p)
  let F := fun z=>W ell p z-k*z^2
  have A (z : ℝ) (Z : z∈Ioo (0:ℝ) (1-p)) :
      HasDerivAt F (first p ell z-2*k*z) z := by
    convert (W_first (ell:=ell) P Z).sub (((hasDerivAt_id z).pow 2).const_mul k) using 1
    simp only [id_eq,mul_one,pow_one,Nat.cast_ofNat]
    ring
  have B (z : ℝ) (Z : z∈Ioo (0:ℝ) (1-p)) :
      HasDerivAt (deriv F) (second p z-2*k) z := by
    have D : HasDerivAt (fun q=>first p ell q-2*k*q) (second p z-2*k) z := by
      have H := W_second (ell:=ell) P Z
      have E : HasDerivAt (first p ell) (second p z) z := by
        apply H.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds Z.1 Z.2] with s S
        exact ((W_first (ell:=ell) P S).deriv).symm
      simpa using E.sub ((hasDerivAt_id z).const_mul (2*k))
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds Z.1 Z.2] with s S
    exact (A s S).deriv
  have Wcont : Continuous (W ell p) := by
    have E : Continuous FranklV10MaskedConstants.bitEntropy := by
      rw [show FranklV10MaskedConstants.bitEntropy = Real.binEntropy from
        funext FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
      exact Real.binEntropy_continuous
    unfold W K0
    have H₁ : Continuous (fun t:ℝ=>0.03*FranklV10MaskedConstants.bitEntropy (p+1/4*t)) :=
      continuous_const.mul (E.comp (continuous_const.add (continuous_const.mul continuous_id)))
    have H₂ : Continuous (fun t:ℝ=>0.97*FranklV10MaskedConstants.bitEntropy (p+1/8*t)) :=
      continuous_const.mul (E.comp (continuous_const.add (continuous_const.mul continuous_id)))
    have H₃ : Continuous (fun t:ℝ=>sourceA*((1-p)*FranklV10MaskedConstants.bitEntropy (t/(1-p)))) :=
      continuous_const.mul (continuous_const.mul (E.comp (continuous_id.div_const _)))
    exact ((H₁.add H₂).sub H₃).sub (continuous_const.mul continuous_id)
  have Conv : ConvexOn ℝ (Icc 0 (1-p)) F := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact (Wcont.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
    · rw [interior_Icc]
      exact fun z Z=>(A z Z).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun z Z=>(B z Z).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z Z
      rw [show deriv^[2] F z=deriv (deriv F) z from rfl,(B z Z).deriv]
      have K := (original_W_count_curvature (ell:=ell) P Z).1.trans
        (original_W_count_curvature (ell:=ell) P Z).2
      rw [show deriv^[2] (W ell p) z=deriv (deriv (W ell p)) z from rfl,(W_second P Z).deriv] at K
      rw [show 4*Da/(1-p)=2*k by unfold k; ring] at K
      exact sub_nonneg.mpr K
  have Led : F τ+(first p ell τ-2*k*τ)*(t-τ)≤F t := by
    have U' : τ∈Icc (0:ℝ) (1-p) := ⟨U.1.le,U.2.le⟩
    rcases lt_trichotomy τ t with H|H|H
    · have X := Conv.le_slope_of_hasDerivAt U' T H (A τ U)
      rw [slope_def_field] at X
      linarith only [(le_div_iff₀ (sub_pos.mpr H)).mp X]
    · rw [←H,sub_self,mul_zero,add_zero]
    · have X := Conv.slope_le_of_hasDerivAt T U' H (A τ U)
      rw [slope_def_field] at X
      have HH := (div_le_iff₀ (sub_pos.mpr H)).mp X
      linarith only [HH,show (first p ell τ-2*k*τ)*(τ-t)=
        -((first p ell τ-2*k*τ)*(t-τ)) by ring]
  rw [(W_first P U).deriv]
  dsimp only [F] at Led
  have C : 2*Da*((t-τ)^2/(1-p))=k*t^2-k*τ^2-2*k*τ*(t-τ) := by
    unfold k
    ring
  rw [C]
  linarith only [Led]

end FranklV22YZB18CountConvexity
#print axioms FranklV22YZB18CountConvexity.original_W_quadratic_support

