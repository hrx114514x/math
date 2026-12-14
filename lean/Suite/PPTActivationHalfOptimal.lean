import Suite.PPTActivationHalf
import Suite.PPTActivationSharpHalf
namespace PPTActivationHalf
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section

theorem exclusion_from_operator_norm_half {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]
    (Q : I→Matrix D D ℂ) (qP : ∀ i,PPTActivationEffects.OrthogonalProjection (Q i))
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1)
    (cap : ‖∑ i,(p i:ℂ)•Q i‖≤(1/2:ℝ)) :
    ∃ E, PPTActivationEffects.IsExclusion Q E := by
  have pos (i : I) : (Q i).PosSemidef := (qP i).2 ▸ matrix_hermitian_sq_psd _ (qP i).1
  have sumP : (∑ i,(p i:ℂ)•Q i).PosSemidef :=
    LeanSuite.PPTSlot.quant_source_psd_finite_sum Finset.univ _ (fun i _=>
      PPTActivationEffects.nonneg_smul (pos i) (p0 i))
  apply exclusion_from_average_half Q qP p p0 ps
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (PPTActivationForward.matrix_positive_operator_cap_iff _ sumP _ (by norm_num)).mp cap

#print axioms exclusion_from_operator_norm_half
end
end PPTActivationHalf
