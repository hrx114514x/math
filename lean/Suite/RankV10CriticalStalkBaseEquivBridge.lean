import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace PPTRank

/-- Affine coordinate change acts on the actual stalk: the target
polynomial algebra structure is the old one pulled through the
inverse polynomial-ring equivalence. -/
theorem actual_stalk_localization_transport_base_coordinate_equiv
    {P Q T : Type*} [CommRing P] [CommRing Q] [CommRing T]
    (M : Submonoid P) [Algebra P T] [IsLocalization M T]
    (e : P≃+*Q) :
    letI : Algebra Q T := ((algebraMap P T).comp e.symm.toRingHom).toAlgebra
    IsLocalization (M.map e.toMonoidHom) T := by
  exact IsLocalization.isLocalization_of_base_ringEquiv M T e

/-- A polynomial section which is nonzero at the actual closed chart
point becomes a unit in its literal local ring. -/
theorem actual_polynomial_stalk_section_unit_when_nonzero
    {W T : Type*} [CommRing T] [Algebra (MvPolynomial W ℂ) T]
    (x : W→ℂ) (Q : Ideal (MvPolynomial W ℂ))
    [Q.IsPrime] [IsLocalization.AtPrime T Q]
    (hQ : Q=RingHom.ker (MvPolynomial.eval x))
    (p : MvPolynomial W ℂ) (hp : MvPolynomial.eval x p≠0) :
    IsUnit (algebraMap (MvPolynomial W ℂ) T p) := by
  have h : p∉Q := by
    rw [hQ]
    exact hp
  exact IsLocalization.map_units T (⟨p,h⟩:Q.primeCompl)

#print axioms actual_stalk_localization_transport_base_coordinate_equiv
#print axioms actual_polynomial_stalk_section_unit_when_nonzero
end PPTRank
