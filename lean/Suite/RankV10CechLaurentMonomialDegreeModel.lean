import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic
namespace PPTRank
open scoped BigOperators

/-- The two exceptional Laurent monomial rows in projective Čech:
empty negative support gives nonnegative degree, and full negative
support gives at most minus the number of projective coordinates. -/
theorem projective_laurent_monomial_extreme_support_degree
    {I : Type*} [Fintype I] (e : I→ℤ) (degree : ℤ)
    (sumDegree : ∑ i,e i=degree)
    (extreme : (∀ i,0≤e i) ∨ ∀ i,e i<0) :
    0≤degree ∨ degree≤-(Fintype.card I : ℤ) := by
  rw [←sumDegree]
  rcases extreme with h|h
  · exact Or.inl (Finset.sum_nonneg fun i _ => h i)
  · right
    calc
      ∑ i,e i ≤ ∑ _i : I,(-1:ℤ) := Finset.sum_le_sum fun i _ => by have H := h i; omega
      _ = -(Fintype.card I : ℤ) := by simp

/-- Local formula for acyclicity of a Čech Laurent-monomial summand
with a proper nonempty negative support. Ordering one allowed toggled
coordinate first gives the cone differential (dx, x-dy): any cycle
(x,y) is the boundary of (y,0). -/
theorem cech_toggle_identity_cone_cycle_is_boundary
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂]
    (d₀ : V₀→+V₁) (d₁ : V₁→+V₂)
    (x : V₁) (y : V₀) (cycle : (d₁ x,x-d₀ y)=(0,0)) :
    ∃ p : V₀, (d₀ p,p-(0:V₀))=(x,y) := by
  refine ⟨y,?_⟩
  have h : x=d₀ y := sub_eq_zero.mp (congrArg Prod.snd cycle)
  simp [h]

#print axioms projective_laurent_monomial_extreme_support_degree
#print axioms cech_toggle_identity_cone_cycle_is_boundary
end PPTRank
