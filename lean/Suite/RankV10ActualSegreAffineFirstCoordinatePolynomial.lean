import Suite.RankV10ActualSegreAffineSectionPolynomial
namespace PPTRank

/-- The first global coordinate becomes the literal affine polynomial
first coordinate (which is 1 in its own pivot chart). -/
theorem actual_segre_dehomogenized_first_coordinate_is_affine_polynomial
    {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]
    (i : I) (j : J) (x : I) :
    (AddMonoidAlgebra.mapDomainRingHom R (segreRestrictChartExponents i j))
      (segreLaurentDehomogenize i j (segreFirstCoordinate (R:=R) (J:=J) x))=
    polynomialToSignedLaurent (segreChartFirstPolynomial i j x) := by
  classical
  have hFirst :
      polynomialToSignedLaurent (segreChartFirstPolynomial (R:=R) i j x)=
        AddMonoidAlgebra.single (segreRestrictChartExponents i j
          (segreDehomogenizationExponent i j (segreLaurentBasisExp x,0))) 1 := by
    unfold segreChartFirstPolynomial
    by_cases hx : x=i
    · rw [dif_neg (not_ne_iff.mpr hx),map_one]
      have H : segreRestrictChartExponents i j
            (segreDehomogenizationExponent i j (segreLaurentBasisExp x,0))=0 := by
        funext u
        cases u with
        | inl a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,
            segreErasePivotExponent,segreLaurentBasisExp,hx,a.2]
        | inr a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,a.2]
      rw [H,AddMonoidAlgebra.one_def]
    · rw [dif_pos hx,polynomial_to_signed_laurent_X]
      congr 1
      funext u
      cases u with
      | inl a =>
        simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,
          segreLaurentBasisExp,a.2,Subtype.ext_iff]
      | inr a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,
          segreLaurentBasisExp,a.2]
  change Finsupp.mapDomain (segreRestrictChartExponents i j)
      (Finsupp.mapDomain (segreDehomogenizationExponent i j)
        (Finsupp.single (segreLaurentBasisExp x,0) 1))=_
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,hFirst]

#print axioms actual_segre_dehomogenized_first_coordinate_is_affine_polynomial
end PPTRank
