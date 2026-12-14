import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E C : Type} [DecidableEq V]

/-- The actual mixed coefficient of a squarefree monomial family along
the feasible box is bounded by the weighted pair coincidence mass. -/
theorem private_monomial_mixed_bounded
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (x : V → ℝ) (hw : ∀ a∈A,0≤w a) (hx : ∀ v,0≤x v ∧ x v≤1)
    (v u : V) :
    let R := A.filter (fun a => v∈vars a ∧ u∈vars a)
    0≤(∑ a ∈ R,w a*(∏ b ∈ ((vars a).erase v).erase u,x b)) ∧
      (∑ a ∈ R,w a*(∏ b ∈ ((vars a).erase v).erase u,x b))≤rankLoad w R := by
  classical
  dsimp only
  constructor
  · exact Finset.sum_nonneg (fun a ha => mul_nonneg (hw a (Finset.mem_filter.mp ha).1)
      (Finset.prod_nonneg (fun b _ => (hx b).1)))
  · apply Finset.sum_le_sum
    intro a ha
    have h : (∏ b ∈ ((vars a).erase v).erase u,x b)≤1 := Finset.prod_le_one (fun b _ => (hx b).1) (fun b _ => (hx b).2)
    simpa using mul_le_mul_of_nonneg_left h (hw a (Finset.mem_filter.mp ha).1)

/-- Same-color pairs contribute no mixed coefficients because every
allowed monomial uses at most one variable of each color. -/
theorem private_monomial_same_color_zero
    (A : Finset E) (vars : E → Finset V) (color : V → C)
    (hColor : ∀ a∈A,Set.InjOn color (↑(vars a) : Set V))
    (v u : V) (hne : v≠u) (hEq : color v=color u) :
    A.filter (fun a => v∈vars a ∧ u∈vars a)=∅ := by
  classical
  ext a
  simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
  intro ha
  exact hne (hColor a ha.1 ha.2.1 ha.2.2 hEq)

#print axioms private_monomial_mixed_bounded
#print axioms private_monomial_same_color_zero
end
end MatroidBounds
