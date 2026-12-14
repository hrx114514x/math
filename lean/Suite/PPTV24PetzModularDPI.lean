import Suite.PPTV24PetzCompressionWitness
import Suite.PPTV24SpectralLogCompression
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "H" => Matrix (R×A) (R×A) ℂ

def modularLogQuadratic {I : Type} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) (p : ρ.PosDef) (s : σ.PosDef) : ℝ :=
  let x := hsVector p.posSemidef.sqrt
  (star x ⬝ᵥ (spectralMatrixFunction (fun u => -Real.log u) (relativeModularMatrix ρ σ)
    (relativeModular_positive ρ σ p s).1 *ᵥ x)).re

theorem partial_trace_modularLogQuadratic_data_processing (ρ σ : H) (p : ρ.PosDef) (s : σ.PosDef) :
    modularLogQuadratic (marginalL ρ) (marginalL σ) (petz_marginal_strict ρ p) (petz_marginal_strict σ s) ≤
      modularLogQuadratic ρ σ p s := by
  obtain ⟨K,hK,ee,xx⟩ := petz_compression_witness ρ σ p s
  let D := relativeModularMatrix ρ σ
  let E := relativeModularMatrix (marginalL ρ) (marginalL σ)
  let hD := relativeModular_positive ρ σ p s
  let hE := relativeModular_positive (marginalL ρ) (marginalL σ) (petz_marginal_strict ρ p) (petz_marginal_strict σ s)
  let x := hsVector (petz_marginal_strict ρ p).posSemidef.sqrt
  let f (u : ℝ) := -Real.log u
  have ee' : Kᴴ*D*K=E := ee
  have e' : (Kᴴ*spectralMatrixFunction f D hD.1*K-spectralMatrixFunction f E hE.1).PosSemidef := by
    have h := spectral_minus_log_compression D hD K hK
    have aux (U W : Matrix (R×R) (R×R) ℂ) (hU : U.IsHermitian) (hW : W.IsHermitian)
        (e : U=W) : spectralMatrixFunction f U hU=spectralMatrixFunction f W hW := by
      subst W
      rfl
    change (Kᴴ*spectralMatrixFunction f D hD.1*K -
      spectralMatrixFunction f (Kᴴ*D*K) (Matrix.isHermitian_conjTranspose_mul_mul K hD.1)).PosSemidef at h
    rw [aux _ E _ hE.1 ee'] at h
    exact h
  have z := Complex.nonneg_iff.mp (e'.2 x)
  change K*ᵥx=hsVector p.posSemidef.sqrt at xx
  rw [Matrix.sub_mulVec,dotProduct_sub,mixed_hs_compression,xx,Complex.sub_re] at z
  exact sub_nonneg.mp z.1

#print axioms partial_trace_modularLogQuadratic_data_processing
end
end LeanSuite.PPTSlot
