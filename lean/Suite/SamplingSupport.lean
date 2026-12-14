import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Rational support compression from the FKS sampling manuscript §7.
This proves the exact support-size conclusion once convex-hull membership
(or an initial finite rational law) is known. It does not construct the
initial law or prove the manuscript's polynomial progress guarantee. -/
namespace LeanSuite.SamplingSupport

open scoped BigOperators
universe u v
variable {E : Type u} [DecidableEq E] [Fintype E]

def indicator (m : Finset E) (e : E) : ℚ := if e ∈ m then 1 else 0

def vertices (valid : Finset E → Prop) : Set (E → ℚ) :=
  Set.range (fun m : {a : Finset E // valid a} => indicator m.val)

omit [Fintype E] in
theorem convexHull_of_rational_law
    {J : Type v} [Fintype J] (valid : Finset E → Prop)
    (m : J → Finset E) (w : J → ℚ)
    (hv : ∀ j, valid (m j)) (hw : ∀ j, 0 ≤ w j)
    (hs : (∑ j, w j) = 1) :
      (fun e => ∑ j, if e ∈ m j then w j else 0) ∈ convexHull ℚ (vertices valid) := by
  apply mem_convexHull_of_exists_fintype w (fun j => indicator (m j)) hw hs
  · intro j
    exact ⟨⟨m j,hv j⟩,rfl⟩
  · funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicator, mul_ite, mul_one, mul_zero]

theorem rational_law_of_support_at_most_succ (valid : Finset E → Prop)
    (y : E → ℚ) (h : y ∈ convexHull ℚ (vertices valid)) :
    ∃ (J : Type u) (jfin : Fintype J) (m : J → Finset E) (w : J → ℚ),
      @Fintype.card J jfin ≤ Fintype.card E + 1 ∧
      (∀ j, valid (m j)) ∧ (∀ j, 0 < w j) ∧
      (∑ j, w j) = 1 ∧
      ∀ e, (∑ j, if e ∈ m j then w j else 0) = y e := by
  obtain ⟨J, jfin, z, w, hz, ha, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h
  letI := jfin
  let chosen (j : J) : {a : Finset E // valid a} :=
    Classical.choose (hz (Set.mem_range_self j))
  have hchosen (j : J) : indicator (chosen j).val = z j :=
    Classical.choose_spec (hz (Set.mem_range_self j))
  have card := ha.card_le_finrank_succ
  have hspan : Module.finrank ℚ ↥(vectorSpan ℚ (Set.range z)) ≤
      Module.finrank ℚ (E → ℚ) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card] at hspan
  refine ⟨J,jfin,fun j => (chosen j).val,w,card.trans (Nat.add_le_add_right hspan 1),
    fun j => (chosen j).property,hw,hs,?_⟩
  intro e
  have he := congrFun hsum e
  simp_rw [← hchosen] at he
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicator, mul_ite, mul_one, mul_zero] using he

theorem compress_existing_rational_matching_law
    {J : Type v} [Fintype J] (valid : Finset E → Prop)
    (m : J → Finset E) (w : J → ℚ)
    (hv : ∀ j, valid (m j)) (hw : ∀ j, 0 ≤ w j)
    (hs : (∑ j, w j) = 1) :
    ∃ (J' : Type u) (jfin : Fintype J') (m' : J' → Finset E) (w' : J' → ℚ),
      @Fintype.card J' jfin ≤ Fintype.card E + 1 ∧
      (∀ j, valid (m' j)) ∧ (∀ j, 0 < w' j) ∧
      (∑ j, w' j) = 1 ∧
      ∀ e, (∑ j, if e ∈ m' j then w' j else 0) = (∑ j, if e ∈ m j then w j else 0) :=
  rational_law_of_support_at_most_succ valid _ (convexHull_of_rational_law valid m w hv hw hs)

#print axioms compress_existing_rational_matching_law
end LeanSuite.SamplingSupport
