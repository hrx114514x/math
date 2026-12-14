import Suite.PPTV24ReferenceEntropyDeficit
import Suite.GlueV11Marginal
import Mathlib.Logic.Equiv.Prod
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL marginalL_psd)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
def siteSplit (S : Finset I) : (I→A) ≃ (({i // i∈S}→A) × ({i // i∉S}→A)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i∈S) (fun _=>A)

def siteReferenceSplit (S : Finset I) :
    (R×(I→A)) ≃ ((R×({i // i∈S}→A)) × ({i // i∉S}→A)) :=
  (Equiv.prodCongr (Equiv.refl R) (siteSplit S)).trans (Equiv.prodAssoc _ _ _).symm

def siteSubsetMatrix (S : Finset I)
    (X : Matrix (R×(I→A)) (R×(I→A)) ℂ) : Matrix (R×({i // i∈S}→A)) (R×({i // i∈S}→A)) ℂ :=
  marginalL (X.submatrix (siteReferenceSplit S).symm (siteReferenceSplit S).symm)

theorem siteSubsetMatrix_psd (S : Finset I) (X : Matrix (R×(I→A)) (R×(I→A)) ℂ)
    (hX : X.PosSemidef) : (siteSubsetMatrix S X).PosSemidef :=
  marginalL_psd (hX.submatrix _)

theorem siteSubsetMatrix_trace (S : Finset I) (X : Matrix (R×(I→A)) (R×(I→A)) ℂ) :
    (siteSubsetMatrix S X).trace=X.trace := by
  unfold siteSubsetMatrix
  rw [link_input_marginal_trace]
  exact Equiv.sum_comp (siteReferenceSplit S).symm (fun i=>X i i)

def siteResetMask (S : Finset I)
    (X : Matrix (R×(I→A)) (R×(I→A)) ℂ) : Matrix (R×(I→A)) (R×(I→A)) ℂ :=
  let J := {i // i∉S}→A
  ((siteSubsetMatrix S X)⊗ₖ((((Fintype.card J:ℝ)⁻¹:ℝ):ℂ)•(1:Matrix J J ℂ))).submatrix
    (siteReferenceSplit S) (siteReferenceSplit S)

theorem siteResetMask_psd (S : Finset I) (X : Matrix (R×(I→A)) (R×(I→A)) ℂ)
    (hX : X.PosSemidef) : (siteResetMask S X).PosSemidef := by
  dsimp [siteResetMask]
  apply Matrix.PosSemidef.submatrix
  apply kronecker_psd_explicit _ _ (siteSubsetMatrix_psd S X hX)
  exact LeanSuite.GlueV10.real_smul_psd _ (by positivity) Matrix.PosSemidef.one

#print axioms siteSubsetMatrix_psd
#print axioms siteSubsetMatrix_trace
#print axioms siteResetMask_psd
end
end LeanSuite.PPTSlot
