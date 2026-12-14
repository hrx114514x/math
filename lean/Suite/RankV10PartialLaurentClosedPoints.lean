import Suite.RankV10PartialLaurentLocalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace PPTRank
open scoped BigOperators

theorem selected_laurent_denominator_contains_variable
    {W R : Type*} [DecidableEq W] [CommRing R] (U : Set W) (i : W) (hi : i∈U) :
    MvPolynomial.X (R:=R) i∈selectedLaurentDenominators U := by
  refine ⟨Finsupp.single i 1,?_,rfl⟩
  intro j hj
  have h : i≠j := fun H => hj (H ▸ hi)
  simp [Finsupp.single_apply,h]

/-- A genuine maximal point of the affine partial Laurent ring is
evaluation at a complex coordinate point where all permitted
denominators are nonzero. Strong Nullstellensatz is applied to the
contracted prime and the single product of inverted variables. -/
theorem actual_partial_laurent_maximal_ideal_is_chart_point
    {W : Type*} [Fintype W]
    (U : Set W) (P : Ideal (partialLaurentSubalgebra U (R:=ℂ))) [P.IsMaximal] :
    ∃ a : W→ℂ, (∀ i∈U,a i≠0) ∧
      ∃ ev : partialLaurentSubalgebra U (R:=ℂ)→+*ℂ,
        ev.comp (polynomialToPartialLaurent U)=MvPolynomial.eval a ∧ RingHom.ker ev=P := by
  classical
  let S := partialLaurentSubalgebra U (R:=ℂ)
  let M := selectedLaurentDenominators (R:=ℂ) U
  let f := polynomialToPartialLaurent (R:=ℂ) U
  letI : Algebra (MvPolynomial W ℂ) S := f.toAlgebra
  letI : IsLocalization M S := actualPartialLaurentLocalization U
  have hP : P.IsMaximal := inferInstance
  let Q := P.comap f
  haveI : Q.IsPrime := Ideal.comap_isPrime f P
  let u : Finset W := Finset.univ.filter (fun i => i∈U)
  let g : MvPolynomial W ℂ := ∏ i∈u,MvPolynomial.X i
  have hg : g∈M := by
    apply Submonoid.prod_mem
    intro i hi
    exact selected_laurent_denominator_contains_variable U i (Finset.mem_filter.mp hi).2
  have hgQ : g∉Q := by
    intro H
    have hu : IsUnit (f g) := IsLocalization.map_units S (⟨g,hg⟩:M)
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ H hu)
  obtain ⟨a,ha,hag⟩ : ∃ a∈MvPolynomial.zeroLocus Q,MvPolynomial.eval a g≠0 := by
    apply Classical.byContradiction
    intro H
    apply hgQ
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro a ha
    apply Classical.byContradiction
    intro hn
    exact H ⟨a,ha,hn⟩
  have haNZ (i : W) (hi : i∈U) : a i≠0 := by
    intro H
    apply hag
    unfold g
    rw [MvPolynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) (by simp [H])
  have hEvUnit (m : M) : IsUnit (MvPolynomial.eval a (m: MvPolynomial W ℂ)) := by
    apply isUnit_iff_ne_zero.mpr
    obtain ⟨e,he,hEq⟩ := m.2
    rw [hEq,MvPolynomial.eval_monomial,one_mul]
    unfold Finsupp.prod
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hU : i∈U := by
      apply Classical.byContradiction
      intro hn
      exact Finsupp.mem_support_iff.mp hi (he i hn)
    exact pow_ne_zero _ (haNZ i hU)
  let ev : S→+*ℂ := IsLocalization.lift hEvUnit
  have hF (x : MvPolynomial W ℂ) : ev (f x)=MvPolynomial.eval a x := IsLocalization.lift_eq hEvUnit x
  have hKer : P≤RingHom.ker ev := by
    intro z hz
    obtain ⟨⟨r,m⟩,hr⟩ := IsLocalization.surj M z
    change z*f (m:MvPolynomial W ℂ)=f r at hr
    have hrQ : r∈Q := by
      change f r∈P
      rw [←hr,mul_comm]
      exact Ideal.mul_mem_left _ _ hz
    have hR : MvPolynomial.eval a r=0 := MvPolynomial.mem_zeroLocus_iff.mp ha _ hrQ
    change ev z=0
    have H := congrArg ev hr
    change ev (z*f (m:MvPolynomial W ℂ))=ev (f r) at H
    rw [map_mul,hF,hF,hR] at H
    exact (mul_eq_zero.mp H).resolve_right (hEvUnit m).ne_zero
  have hKerProper : RingHom.ker ev≠⊤ := RingHom.ker_ne_top ev
  exact ⟨a,haNZ,ev,RingHom.ext hF,(hP.eq_of_le hKerProper hKer).symm⟩

#print axioms actual_partial_laurent_maximal_ideal_is_chart_point
end PPTRank
