import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
namespace PPTRank

/-- Boundary chase for the rightmost column of a bounded total complex.
At each column, a primitive of a pure-edge element can be replaced by
one in the next column with exactly the same differential. Once all
columns are removed, the ambient edge element was zero. -/
theorem bounded_total_complex_rightmost_edge_injective_by_boundary_chase
    {B H V : Type*} [Zero B] [Zero H] [Zero V]
    (D : B→H) (edge : V→H) (d0 : D 0=0) (edge0 : edge 0=0)
    (edgeInj : Function.Injective edge) (F : ℕ→Set B) (L : ℕ)
    (exhaustive : F 0=⊤) (terminal : F L⊆{0})
    (remove : ∀ j<L,∀ (a : V) (b : B), b∈ F j → D b=edge a →
      ∃ b'∈ F (j+1), D b'=edge a)
    (a : V) (primitive : ∃ b,D b=edge a) :
    a=0 := by
  have h (j : ℕ) (hj : j≤L) : ∃ b∈F j,D b=edge a := by
    induction j with
    | zero =>
      obtain ⟨b,hb⟩ := primitive
      exact ⟨b,exhaustive.symm ▸ trivial,hb⟩
    | succ j ih =>
      obtain ⟨b,hb,hD⟩ := ih (by omega)
      exact remove j (by omega) a b hb hD
  obtain ⟨b,hb,hDb⟩ := h L le_rfl
  have hz : b=0 := terminal hb
  apply edgeInj
  rw [edge0,←hDb,hz,d0]

/-- One column elimination is an actual chain operation: subtracting the
boundary of a lifted vertical primitive removes the leading component
without changing the original differential. -/
theorem total_complex_remove_leading_column_by_lifted_boundary
    {R B H U W : Type*} [Ring R]
    [AddCommGroup B] [Module R B] [AddCommGroup H] [Module R H]
    [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]
    (D : B→ₗ[R] H) (δ : W→ₗ[R] B)
    (squareZero : ∀ w,D (δ w)=0)
    (F G : Submodule R B) (π : B→ₗ[R] U)
    (detect : ∀ b∈F,π b=0→b∈G)
    (b : B) (hb : b∈F) (w : W) (hw : δ w∈F)
    (verticalPrimitive : π (δ w)=π b) :
    ∃ b'∈G,D b'=D b := by
  refine ⟨b-δ w,detect _ (F.sub_mem hb hw) ?_,?_⟩
  · rw [map_sub,verticalPrimitive,sub_self]
  · rw [map_sub,squareZero,sub_zero]

#print axioms total_complex_remove_leading_column_by_lifted_boundary
#print axioms bounded_total_complex_rightmost_edge_injective_by_boundary_chase
end PPTRank
