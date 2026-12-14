import Suite.RankV10PartialLaurentLocalization
import Mathlib.RingTheory.Polynomial.Basic
namespace PPTRank

theorem selected_laurent_denominators_nonzero
    {W R : Type*} [CommRing R] [Nontrivial R] (U : Set W)
    (d : MvPolynomial W R) (hd : d∈selectedLaurentDenominators U) : d≠0 := by
  obtain ⟨e,_,rfl⟩ := hd
  intro h
  have H := congrArg (MvPolynomial.coeff e) h
  classical
  rw [MvPolynomial.coeff_monomial,if_pos rfl,MvPolynomial.coeff_zero] at H
  exact one_ne_zero H

theorem actual_partial_laurent_isDomain
    {W R : Type*} [Fintype W] [CommRing R] [IsDomain R] (U : Set W) :
    IsDomain (partialLaurentSubalgebra U (R:=R)) := by
  let S := partialLaurentSubalgebra U (R:=R)
  letI : Algebra (MvPolynomial W R) (↥S) := (polynomialToPartialLaurent (R:=R) U).toAlgebra
  letI : IsLocalization (selectedLaurentDenominators U) (↥S) := actualPartialLaurentLocalization U
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (MvPolynomial W R) (S:=↥S) (M:=selectedLaurentDenominators (R:=R) U) (fun d hd =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (selected_laurent_denominators_nonzero U d hd))

#print axioms actual_partial_laurent_isDomain
end PPTRank
