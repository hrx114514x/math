import Suite.RankV10SegreAffineToPartialLaurent
import Suite.RankV10ActualSegreLaurentSections
namespace PPTRank
open scoped BigOperators

noncomputable def segreChartFirstPolynomial
    {I J R : Type*} [DecidableEq I] [CommRing R] (i : I) (j : J) (x : I) :
    MvPolynomial (SegrePuncturedChartVariables i j) R :=
  if h : x≠i then MvPolynomial.X (Sum.inl ⟨x,h⟩) else 1

noncomputable def segreChartSecondPolynomial
    {I J R : Type*} [DecidableEq J] [CommRing R] (i : I) (j : J) (y : J) :
    MvPolynomial (SegrePuncturedChartVariables i j) R :=
  if h : y≠j then MvPolynomial.X (Sum.inr ⟨y,h⟩) else 1

/-- Literal affine polynomial of the original homogeneous bilinear
section after making the two selected pivot coordinates equal to 1. -/
noncomputable def segreActualAffineBilinearPolynomial
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (i : I) (j : J) (c : I→J→R) : MvPolynomial (SegrePuncturedChartVariables i j) R :=
  ∑ x,∑ y,MvPolynomial.C (c x y)*
    segreChartFirstPolynomial i j x*segreChartSecondPolynomial i j y

theorem polynomial_to_signed_laurent_C
    {W R : Type*} [CommRing R] (r : R) :
    polynomialToSignedLaurent (MvPolynomial.C (σ:=W) r)=AddMonoidAlgebra.single 0 r := by
  rw [MvPolynomial.C_apply,polynomial_to_signed_laurent_monomial,map_zero]

theorem polynomial_to_signed_laurent_X
    {W R : Type*} [DecidableEq W] [CommRing R] (x : W) :
    polynomialToSignedLaurent (MvPolynomial.X (R:=R) x)=
      AddMonoidAlgebra.single (segreLaurentBasisExp x) 1 := by
  change polynomialToSignedLaurent (MvPolynomial.monomial (Finsupp.single x 1) 1)=_
  rw [polynomial_to_signed_laurent_monomial]
  congr 1
  funext y
  change ((Finsupp.single x (1:ℕ) y:ℕ):ℤ)=(if y=x then 1 else 0)
  by_cases h : x=y
  · subst y
    simp
  · simp [Finsupp.single_apply,h,Ne.symm h]

/-- The Laurent representative of the original bilinear section becomes
the stated actual affine polynomial ring element in each fixed chart. -/
theorem actual_segre_dehomogenized_bilinear_section_is_affine_polynomial
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (i : I) (j : J) (c : I→J→R) :
    (AddMonoidAlgebra.mapDomainRingHom R (segreRestrictChartExponents i j))
      (segreLaurentDehomogenize i j (segreCoordinateBilinearSection c))=
    polynomialToSignedLaurent (segreActualAffineBilinearPolynomial i j c) := by
  classical
  unfold segreCoordinateBilinearSection segreActualAffineBilinearPolynomial
  simp only [map_sum,map_mul,polynomial_to_signed_laurent_C]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change Finsupp.mapDomain (segreRestrictChartExponents i j)
      (Finsupp.mapDomain (segreDehomogenizationExponent i j)
        (Finsupp.single (segreLaurentBasisExp x,segreLaurentBasisExp y) (c x y))) = _
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]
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
  have hSecond :
      polynomialToSignedLaurent (segreChartSecondPolynomial (R:=R) i j y)=
        AddMonoidAlgebra.single (segreRestrictChartExponents i j
          (segreDehomogenizationExponent i j (0,segreLaurentBasisExp y))) 1 := by
    unfold segreChartSecondPolynomial
    by_cases hy : y=j
    · rw [dif_neg (not_ne_iff.mpr hy),map_one]
      have H : segreRestrictChartExponents i j
            (segreDehomogenizationExponent i j (0,segreLaurentBasisExp y))=0 := by
        funext u
        cases u with
        | inl a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,a.2]
        | inr a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,
            segreErasePivotExponent,segreLaurentBasisExp,hy,a.2]
      rw [H,AddMonoidAlgebra.one_def]
    · rw [dif_pos hy,polynomial_to_signed_laurent_X]
      congr 1
      funext u
      cases u with
      | inl a => simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,
          segreLaurentBasisExp,a.2]
      | inr a =>
        simp [segreRestrictChartExponents,segreDehomogenizationExponent,segreErasePivotExponent,
          segreLaurentBasisExp,a.2,Subtype.ext_iff]
  rw [hFirst,hSecond,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,
    zero_add,mul_one,mul_one,←map_add,←map_add]
  simp [Prod.mk_add_mk]

#print axioms actual_segre_dehomogenized_bilinear_section_is_affine_polynomial
end PPTRank
