import Suite.RankV10CoordinateKoszulExactArrays
import Mathlib.Algebra.MvPolynomial.Basic
namespace PPTRank
open scoped BigOperators

noncomputable def coordIntToNatExponent {I : Type*} [Finite I] (a : I→ℤ) : I→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)

def coordNatToIntExponent {I : Type*} (a : I→₀ℕ) : I→ℤ := fun i => a i

noncomputable def coordPolynomialCoeffAtInt {I R : Type*} [Finite I] [CommRing R]
    (a : I→ℤ) (p : MvPolynomial I R) : R := by
  classical
  exact if ∀ i,0≤a i then MvPolynomial.coeff (coordIntToNatExponent a) p else 0

theorem coordIntToNatExponent_apply {I : Type*} [Finite I] (a : I→ℤ) (i : I) :
    coordIntToNatExponent a i = (a i).toNat := rfl

theorem coordIntToNatExponent_nat {I : Type*} [Finite I] (a : I→₀ℕ) :
    coordIntToNatExponent (coordNatToIntExponent a)=a := by
  ext i
  simp [coordIntToNatExponent_apply,coordNatToIntExponent]

/-- Actual MvPolynomial multiplication by an independent coordinate is
the signed-exponent lowering operation used by the Koszul array model. -/
theorem coord_polynomial_int_coefficient_of_mul_variable
    {I R : Type*} [Finite I] [DecidableEq I] [CommRing R]
    (a : I→ℤ) (i : I) (p : MvPolynomial I R) :
    coordPolynomialCoeffAtInt a (MvPolynomial.X i*p)=
      coordPolynomialCoeffAtInt (coordKoszulLowerAt i a) p := by
  classical
  unfold coordPolynomialCoeffAtInt
  by_cases ha : ∀ j,0≤a j
  · rw [if_pos ha,MvPolynomial.coeff_X_mul']
    by_cases hz : a i=0
    · have hz' : i∉(coordIntToNatExponent a).support := by
        simp [Finsupp.mem_support_iff,coordIntToNatExponent_apply,hz]
      rw [if_neg hz']
      have hn : ¬∀ j,0≤coordKoszulLowerAt i a j := by
        intro H
        have H' := H i
        simp [coordKoszulLowerAt,hz] at H'
      rw [if_neg hn]
    · have hiPos : 0<a i := lt_of_le_of_ne (ha i) (Ne.symm hz)
      have hs : i∈(coordIntToNatExponent a).support := by
        rw [Finsupp.mem_support_iff,coordIntToNatExponent_apply]
        omega
      have hn : ∀ j,0≤coordKoszulLowerAt i a j := by
        intro j
        by_cases H : j=i
        · subst j
          simp [coordKoszulLowerAt]
          omega
        · simpa [coordKoszulLowerAt,H] using ha j
      rw [if_pos hs,if_pos hn]
      congr 1
      ext j
      simp only [Finsupp.tsub_apply,coordIntToNatExponent_apply,coordKoszulLowerAt,
        Finsupp.single_apply]
      by_cases H : j=i
      · subst j
        simp only [if_true]
        omega
      · rw [if_neg H,if_neg (Ne.symm H),Nat.sub_zero,sub_zero]
  · have H : ∃ j,a j<0 := by
      apply Classical.byContradiction
      intro h
      exact ha (fun j => le_of_not_gt (fun hn => h ⟨j,hn⟩))
    obtain ⟨j,hj⟩ := H
    have hn : ¬∀ j,0≤coordKoszulLowerAt i a j := by
      intro H
      have H' := H j
      unfold coordKoszulLowerAt at H'
      split_ifs at H' <;> omega
    rw [if_neg ha,if_neg hn]

/-- Genuine polynomial Koszul differential has exactly the array
coefficients, so no alternate notion of local exactness is substituted. -/
theorem coord_polynomial_actual_koszul_matches_coefficients
    {I R : Type*} [Finite I] [LinearOrder I] [CommRing R]
    (A : Finset I) (c : Finset I→MvPolynomial I R) (s : Finset I) (a : I→ℤ) :
    coordPolynomialCoeffAtInt a
      (weightedKoszulDifferential (fun i => if i∈A then MvPolynomial.X i else 0) c s) =
    coordinateKoszulCoefficientDifferential A (fun s a => coordPolynomialCoeffAtInt a (c s)) s a := by
  classical
  have hsum (T : Finset I) (f : I→MvPolynomial I R) :
      coordPolynomialCoeffAtInt a (∑ i∈T,f i)=∑ i∈T,coordPolynomialCoeffAtInt a (f i) := by
    unfold coordPolynomialCoeffAtInt
    by_cases h : ∀ i,0≤a i
    · simp only [if_pos h,MvPolynomial.coeff_sum]
    · simp only [if_neg h,Finset.sum_const_zero]
  have hscalar (r : R) (p : MvPolynomial I R) :
      coordPolynomialCoeffAtInt a (MvPolynomial.C r*p)=r*coordPolynomialCoeffAtInt a p := by
    unfold coordPolynomialCoeffAtInt
    by_cases h : ∀ i,0≤a i
    · simp [h,MvPolynomial.coeff_C_mul]
    · simp [h]
  have hzero : coordPolynomialCoeffAtInt a (0 : MvPolynomial I R)=0 := by
    unfold coordPolynomialCoeffAtInt
    split_ifs <;> simp
  unfold weightedKoszulDifferential coordinateKoszulCoefficientDifferential
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hAi : i∈A
  · dsimp only
    have hSign (n : ℕ) : (-1:MvPolynomial I R)^n=MvPolynomial.C ((-1:R)^n) := by
      rw [map_pow,map_neg,map_one]
    rw [if_pos hAi,if_pos hAi,hSign,mul_assoc,hscalar,coord_polynomial_int_coefficient_of_mul_variable]
  · simp only [if_neg hAi,mul_zero,zero_mul,hzero]

#print axioms coord_polynomial_int_coefficient_of_mul_variable
#print axioms coord_polynomial_actual_koszul_matches_coefficients
end PPTRank
