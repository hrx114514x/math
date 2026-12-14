import Suite.PPTV24SpectralEntropyDiagonal
import Suite.PPTV24MatchedReferenceUmegaki
namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators Topology
open Filter
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def spectralShiftEntropy (X : M) (hX : X.IsHermitian) (t : ℝ) : ℝ :=
  ∑ i, Real.negMulLog (hX.eigenvalues i+t)

theorem spectralShiftEntropy_continuous (X : M) (hX : X.IsHermitian) :
    Continuous (spectralShiftEntropy X hX) := by
  unfold spectralShiftEntropy
  exact continuous_finset_sum _ fun i _ => Real.continuous_negMulLog.comp
    (continuous_const.add continuous_id)

theorem spectralShiftEntropy_zero (X : M) (hX : X.IsHermitian) :
    spectralShiftEntropy X hX 0=vonNeumannSpectral X hX := by
  simp [spectralShiftEntropy,vonNeumannSpectral]

theorem spectralShiftEntropy_eq (X : M) (hX : X.PosSemidef) (t : ℝ) (t0 : 0≤t)
    (h : (X+(t:ℂ)•(1:M)).PosSemidef) :
    spectralShiftEntropy X hX.1 t=vonNeumannSpectral _ h.1 := by
  let U : M := hX.1.eigenvectorUnitary
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hX.1.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hX.1.eigenvectorUnitary.property
  let v : I→ℝ := fun i=>hX.1.eigenvalues i+t
  have ve : Matrix.diagonal (Complex.ofReal∘v)=
      Matrix.diagonal (Complex.ofReal∘hX.1.eigenvalues)+(t:ℂ)•(1:M) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [v,Matrix.diagonal_apply]
    · simp [v,Matrix.diagonal_apply,Matrix.one_apply,hij]
  have eq : X+(t:ℂ)•(1:M)=U*Matrix.diagonal (Complex.ofReal∘v)*Uᴴ := by
    rw [ve,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uu]
    exact congrArg (fun Z : M=>Z+(t:ℂ)•(1:M)) hX.1.spectral_theorem
  exact (spectral_entropy_of_unitary_diagonal _ h U uu u'u v
    (fun i=>add_nonneg (hX.eigenvalues_nonneg i) t0) eq).symm

theorem spectralShiftEntropy_fourterm_limit
    {J K L : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L]
    (X : M) (Y : Matrix J J ℂ) (Z : Matrix K K ℂ) (W : Matrix L L ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (hW : W.IsHermitian)
    (a b c d : ℝ)
    (h : ∀ t : ℝ, 0<t → spectralShiftEntropy X hX (a*t)+spectralShiftEntropy Y hY (b*t) ≤
      spectralShiftEntropy Z hZ (c*t)+spectralShiftEntropy W hW (d*t)) :
    vonNeumannSpectral X hX+vonNeumannSpectral Y hY ≤
      vonNeumannSpectral Z hZ+vonNeumannSpectral W hW := by
  let fx := fun t => spectralShiftEntropy X hX (a*t)+spectralShiftEntropy Y hY (b*t)
  let fy := fun t => spectralShiftEntropy Z hZ (c*t)+spectralShiftEntropy W hW (d*t)
  have cx : Continuous fx := (spectralShiftEntropy_continuous X hX |>.comp
    (continuous_const.mul continuous_id)).add (spectralShiftEntropy_continuous Y hY |>.comp
    (continuous_const.mul continuous_id))
  have cy : Continuous fy := (spectralShiftEntropy_continuous Z hZ |>.comp
    (continuous_const.mul continuous_id)).add (spectralShiftEntropy_continuous W hW |>.comp
    (continuous_const.mul continuous_id))
  have e : fx 0 ≤ fy 0 := by
    have hx : Tendsto fx (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (fx 0)) :=
      cx.continuousAt.continuousWithinAt
    have hy : Tendsto fy (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (fy 0)) :=
      cy.continuousAt.continuousWithinAt
    apply le_of_tendsto_of_tendsto hx hy
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht
  simpa [fx,fy,spectralShiftEntropy_zero] using e

#print axioms spectralShiftEntropy_fourterm_limit
#print axioms spectralShiftEntropy_continuous
#print axioms spectralShiftEntropy_eq
end
end LeanSuite.PPTSlot
