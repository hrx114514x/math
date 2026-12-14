import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 2300000

/-- The actual algebraic no-points-at-infinity premise gives powers of
every coordinate in the specialized ideal, by Nullstellensatz over ℂ. -/
theorem origin_only_zero_locus_contains_coordinate_powers
    {I : Type*} [Finite I] (J : Ideal (MvPolynomial I ℂ))
    (hJ : MvPolynomial.zeroLocus J ⊆ {0}) :
    ∃ e : I → ℕ, ∀ i, (MvPolynomial.X i)^e i ∈ J := by
  classical
  have h (i : I) : MvPolynomial.X i ∈ J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    have he : z = 0 := hJ hz
    simp [he]
  choose e he using fun i => Ideal.mem_radical_iff.mp (h i)
  exact ⟨e,he⟩

/-- Once coordinate powers belong to an ideal, all sufficiently high
homogeneous pieces belong to the actual ideal. This proves the graded
vanishing at infinity needed for dehomogenization stabilization. -/
theorem coordinate_powers_force_high_homogeneous_membership
    {I : Type*} [Fintype I] (J : Ideal (MvPolynomial I ℂ))
    (e : I → ℕ) (he : ∀ i, (MvPolynomial.X i)^e i ∈ J) :
    ∀ (m : ℕ), (∑ i, e i) < m → ∀ p : MvPolynomial I ℂ, p.IsHomogeneous m → p ∈ J := by
  classical
  intro m hm p hp
  rw [p.as_sum]
  apply J.sum_mem
  intro v hv
  have hcv := MvPolynomial.mem_support_iff.mp hv
  have hvd : v.degree = m := by
    have he := hp hcv
    change Finsupp.weight (fun _ : I => 1) v = m at he
    rw [← Finsupp.degree_eq_weight_one] at he
    exact he
  have hfin : v.degree = ∑ i, v i := by
    change v.sum (fun _ d => d) = ∑ i, v i
    rw [Finsupp.sum_fintype]
    simp
  obtain ⟨i,hi⟩ : ∃ i, e i ≤ v i := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).le)
    rw [← hfin,hvd] at hle
    exact (Nat.not_le_of_lt hm) hle
  let a := Finsupp.single i (e i)
  have ha : a ≤ v := Finsupp.single_le_iff.mpr hi
  have heq : MvPolynomial.monomial v (MvPolynomial.coeff v p) =
      MvPolynomial.X i ^ e i * MvPolynomial.monomial (v-a) (MvPolynomial.coeff v p) := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,one_mul,
      show Finsupp.single i (e i) + (v-a) = v by
        rw [show Finsupp.single i (e i) = a from rfl,add_comm,tsub_add_cancel_of_le ha]]
  rw [heq,mul_comm]
  exact J.mul_mem_left _ (he i)

#print axioms origin_only_zero_locus_contains_coordinate_powers
#print axioms coordinate_powers_force_high_homogeneous_membership
end PPTRank
