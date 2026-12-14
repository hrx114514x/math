import Suite.RankV10CoordinateKoszulPolynomialCoefficients
import Mathlib.Data.Fintype.Powerset
namespace PPTRank
open scoped BigOperators

theorem coordNatToIntExponent_int_of_nonneg
    {I : Type*} [Finite I] (a : I→ℤ) (ha : ∀ i,0≤a i) :
    coordNatToIntExponent (coordIntToNatExponent a)=a := by
  funext i
  rw [show coordNatToIntExponent (coordIntToNatExponent a) i=
    (coordIntToNatExponent a i : ℤ) from rfl,coordIntToNatExponent_apply,Int.toNat_of_nonneg (ha i)]

theorem coordPolynomialCoeffAtInt_nat
    {I R : Type*} [Finite I] [CommRing R] (a : I→₀ℕ) (p : MvPolynomial I R) :
    coordPolynomialCoeffAtInt (coordNatToIntExponent a) p=MvPolynomial.coeff a p := by
  have h : ∀ i,0≤coordNatToIntExponent a i := fun i => Int.natCast_nonneg _
  simp only [coordPolynomialCoeffAtInt,if_pos h,coordIntToNatExponent_nat]

/-- Actual polynomial exactness of the Koszul complex for independent
coordinate variables plus redundant zero generators, in every wedge
degree below the number of independent coordinates. -/
theorem coordinate_koszul_polynomial_cycle_below_normal_rank_is_boundary
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (A : Finset I) (p : ℕ) (hp : p < A.card)
    (c : Finset I→MvPolynomial I R)
    (degree : ∀ s,s.card≠p→c s=0)
    (closed : ∀ s,weightedKoszulDifferential (fun i => if i∈A then MvPolynomial.X i else 0) c s=0) :
    ∃ e : Finset I→MvPolynomial I R,
      (∀ s,s.card+1≠p→e s=0) ∧
      ∀ s,weightedKoszulDifferential (fun i => if i∈A then MvPolynomial.X i else 0) e s=c s := by
  classical
  let C (s : Finset I) (a : I→ℤ) : R := coordPolynomialCoeffAtInt a (c s)
  have hNonneg (s : Finset I) (a : I→ℤ) (h : ∃ i,a i < 0) : C s a=0 := by
    obtain ⟨i,hi⟩ := h
    have hn : ¬∀ j,0≤a j := fun H => (not_le_of_gt hi) (H i)
    simp [C,coordPolynomialCoeffAtInt,hn]
  have hDegree (s : Finset I) (a : I→ℤ) (h : s.card≠p) : C s a=0 := by
    simp [C,degree s h,coordPolynomialCoeffAtInt]
  have hClosed (s : Finset I) (a : I→ℤ) : coordinateKoszulCoefficientDifferential A C s a=0 := by
    rw [←coord_polynomial_actual_koszul_matches_coefficients A c s a,closed s]
    simp [coordPolynomialCoeffAtInt]
  obtain ⟨e,heNonneg,heDegree,heFinite,he⟩ :=
    coordinate_koszul_array_cycle_below_normal_rank_is_boundary A p hp C hNonneg hDegree hClosed
  let E (s : Finset I) : Finset (I→₀ℕ) :=
    Finset.univ.biUnion (fun u : Finset I => (c u).support.image
      (fun d => coordIntToNatExponent (coordKoszulShift A s (coordKoszulUnshift A u (coordNatToIntExponent d)))))
  have hE (s : Finset I) (d : I→₀ℕ) (hd : e s (coordNatToIntExponent d)≠0) : d∈E s := by
    obtain ⟨u,hu⟩ := heFinite s _ hd
    let b := coordKoszulShift A u (coordKoszulUnshift A s (coordNatToIntExponent d))
    have hb : ∀ i,0≤b i := by
      intro i
      by_contra h
      exact hu (hNonneg _ _ ⟨i,lt_of_not_ge h⟩)
    have hu' : coordIntToNatExponent b∈(c u).support :=
      MvPolynomial.mem_support_iff.mpr (by simpa [C,coordPolynomialCoeffAtInt,hb,b] using hu)
    apply Finset.mem_biUnion.mpr
    refine ⟨u,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hu',?_⟩⟩
    rw [coordNatToIntExponent_int_of_nonneg b hb]
    change coordIntToNatExponent (coordKoszulShift A s (coordKoszulUnshift A u
      (coordKoszulShift A u (coordKoszulUnshift A s (coordNatToIntExponent d)))))=d
    rw [coordKoszulShift_leftInverse,coordKoszulShift_rightInverse,coordIntToNatExponent_nat]
  let P (s : Finset I) : MvPolynomial I R :=
    Finsupp.onFinset (E s) (fun d => e s (coordNatToIntExponent d)) (hE s)
  have hPN (s : Finset I) (d : I→₀ℕ) :
      MvPolynomial.coeff d (P s)=e s (coordNatToIntExponent d) := Finsupp.onFinset_apply
  have hP (s : Finset I) (a : I→ℤ) : coordPolynomialCoeffAtInt a (P s)=e s a := by
    unfold coordPolynomialCoeffAtInt
    by_cases h : ∀ i,0≤a i
    · rw [if_pos h,hPN,coordNatToIntExponent_int_of_nonneg _ h]
    · rw [if_neg h]
      symm
      apply heNonneg
      push_neg at h
      exact h
  refine ⟨P,?_,?_⟩
  · intro s hs
    ext d
    rw [hPN,heDegree _ _ hs,MvPolynomial.coeff_zero]
  · intro s
    ext d
    rw [←coordPolynomialCoeffAtInt_nat d,coord_polynomial_actual_koszul_matches_coefficients]
    simp_rw [hP]
    rw [he]
    exact coordPolynomialCoeffAtInt_nat d (c s)

#print axioms coordinate_koszul_polynomial_cycle_below_normal_rank_is_boundary
end PPTRank
