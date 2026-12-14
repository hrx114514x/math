import Suite.PPTProductZerosAppendixArithmeticPlaces
import Mathlib.RingTheory.Ideal.Quotient.Operations

open scoped NumberField
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 350000

variable {K : Type} [Field K] [NumberField K] {q : ℕ} [Fact q.Prime]

def appendixRestrictionToIntegers (σ : K ≃ₐ[ℚ] K) : (𝓞 K) ≃+* (𝓞 K) :=
  NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv

def appendixDecompositionPreserves (a : AppendixArithmeticPlace K q)
    (σ : K ≃ₐ[ℚ] K) : Prop :=
  a.prime.map (appendixRestrictionToIntegers σ).toRingHom = a.prime

/-- The actual residue restriction of any place-preserving automorphism. -/
def appendixActualResidueRestriction (a : AppendixArithmeticPlace K q)
    (σ : K ≃ₐ[ℚ] K) (h : appendixDecompositionPreserves a σ) :
    AppendixResidueField a ≃+* AppendixResidueField a :=
  Ideal.quotientEquiv a.prime a.prime (appendixRestrictionToIntegers σ) h.symm

@[simp] theorem appendix_actual_residue_restriction_reduce
    (a : AppendixArithmeticPlace K q) (σ : K ≃ₐ[ℚ] K)
    (h : appendixDecompositionPreserves a σ) (x : 𝓞 K) :
    appendixActualResidueRestriction a σ h (appendixResidueReduction a x) =
      appendixResidueReduction a (appendixRestrictionToIntegers σ x) :=
  Ideal.quotientEquiv_mk _ _ _ _ _

/-- Named arithmetic statement not asserted by this module: every prime-field
residue automorphism is realized as a restriction of a place-preserving
characteristic-zero automorphism. -/
def AppendixResidueRestrictionSurjective (a : AppendixArithmeticPlace K q) : Prop :=
  ∀ τ : AppendixResidueField a ≃ₐ[ZMod q] AppendixResidueField a,
    ∃ σ : K ≃ₐ[ℚ] K, ∃ h : appendixDecompositionPreserves a σ,
      appendixActualResidueRestriction a σ h = τ.toRingEquiv

#print axioms appendix_actual_residue_restriction_reduce
end
end LeanSuite.PPTSlot

