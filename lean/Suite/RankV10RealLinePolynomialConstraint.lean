import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- A complex polynomial vanishing on a real line outside the roots of
a nonzero real polynomial vanishes identically. This is the
dense-to-everywhere step for the augmented maximal minors. -/
theorem complex_poly_eq_zero_of_real_cofinite_roots
    (P : Polynomial ℂ) (Q : Polynomial ℝ) (hQ : Q≠0)
    (h : ∀ t : ℝ, Q.eval t≠0 → P.eval (t:ℂ)=0) : P=0 := by
  classical
  by_contra hP
  have badQ := Polynomial.finite_setOf_isRoot hQ
  have badP := (Polynomial.finite_setOf_isRoot hP).preimage
    (Complex.ofReal_injective.injOn : Set.InjOn (fun t : ℝ => (t:ℂ)) _)
  have hf : (Set.univ : Set ℝ) ⊆ {t | Q.IsRoot t} ∪
      ((fun t : ℝ => (t:ℂ)) ⁻¹' {z | P.IsRoot z}) := by
    intro t _
    by_cases ht : Q.eval t=0
    · exact Or.inl ht
    · exact Or.inr (h t ht)
  have HH := (badQ.union badP).subset hf
  exact Set.infinite_univ HH

/-- Generic line-polynomial nonvanishing plus one common witness
suffices to spread the zero of one polynomially varying complex
constraint to all parameters, including the exceptional slices. -/
theorem complex_constraint_zero_from_common_real_line_polynomial_witness
    {A ι : Type*} [AddCommGroup A] [Module ℝ A]
    (f : ι → A → ℝ) (G : A → ℂ) (good : Finset ι)
    (y : A) (hy : ∀ i ∈ good, f i y≠0)
    (lineF : ∀ i x, ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t=f i (x+t • (y-x)))
    (lineG : ∀ x, ∃ P : Polynomial ℂ, ∀ t : ℝ, P.eval (t:ℂ)=G (x+t • (y-x)))
    (h : ∀ a, (∀ i ∈ good, f i a≠0) → G a=0) :
    ∀ a, G a=0 := by
  classical
  intro a
  choose Q hQ using fun i => lineF i a
  obtain ⟨P,hP⟩ := lineG a
  let T : Polynomial ℝ := ∏ i ∈ good, Q i
  have hT : T≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hz
    have H := hQ i 1
    exact hy i hi (by simpa [hz] using H.symm)
  have hP0 : P=0 := by
    apply complex_poly_eq_zero_of_real_cofinite_roots P T hT
    intro t ht
    rw [hP]
    apply h
    intro i hi hf
    have hzero : (Q i).eval t=0 := (hQ i t).trans hf
    apply ht
    change (Polynomial.evalRingHom t) T=0
    rw [show T = ∏ i ∈ good, Q i by rfl,map_prod]
    exact Finset.prod_eq_zero hi hzero
  have H := hP 0
  simpa [hP0] using H.symm

#print axioms complex_poly_eq_zero_of_real_cofinite_roots
#print axioms complex_constraint_zero_from_common_real_line_polynomial_witness

end PPTRank
