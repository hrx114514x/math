import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 2400000

/-- Polynomial coordinate of an affine chart of a projective parameter. -/
noncomputable def normalizedProjectiveCoord {I J : Type} [DecidableEq I]
    (j : I) (inc : {i : I // i ≠ j} → J) (i : I) : MvPolynomial J ℂ :=
  if h : i = j then 1 else MvPolynomial.X (inc ⟨i,h⟩)

/-- Projectivized linear-plus-bilinear image. One pivot normalizes the
second variable and the other normalizes the output weights. The chart
has (number of output weights − 1) + (second dimension − 1) parameters.
This is the exact polynomial chart count behind the projected old normal
images in the source. -/
noncomputable def linearPlusBilinearChart {R U Y E : Type}
    [Fintype R] [Fintype U] [Fintype Y] [DecidableEq (R ⊕ U)] [DecidableEq Y]
    (lin : R → E → ℂ) (bil : U → Y → E → ℂ) (i : R ⊕ U) (j : Y) (e : E) :
    MvPolynomial ({a : R ⊕ U // a ≠ i} ⊕ {b : Y // b ≠ j}) ℂ :=
  (∑ r : R, normalizedProjectiveCoord i Sum.inl (Sum.inl r) * MvPolynomial.C (lin r e)) +
  (∑ u : U, ∑ y : Y, normalizedProjectiveCoord i Sum.inl (Sum.inr u) *
    normalizedProjectiveCoord j Sum.inr y * MvPolynomial.C (bil u y e))

private theorem eval_projective_chart_coord
    {I J : Type} [DecidableEq I] (j : I) (inc : {i : I // i ≠ j} → J)
    (f : I → ℂ) (hj : f j ≠ 0) (t : J → ℂ)
    (ht : ∀ i : {i : I // i ≠ j}, t (inc i) = f i / f j) (i : I) :
    MvPolynomial.eval t (normalizedProjectiveCoord j inc i) = f i / f j := by
  by_cases hi : i = j
  · subst i
    simp [normalizedProjectiveCoord,hj]
  · simp [normalizedProjectiveCoord,hi,ht]

/-- Every actual nonzero derivative direction in a linear-plus-bilinear
family belongs to one of the finite polynomial charts up to nonzero scalar. -/
theorem linear_plus_bilinear_directions_cover_by_polynomial_charts
    {R U Y E : Type} [Fintype R] [Fintype U] [Fintype Y]
    [DecidableEq (R ⊕ U)] [DecidableEq Y]
    (lin : R → E → ℂ) (bil : U → Y → E → ℂ)
    (r : R → ℂ) (u : U → ℂ) (y : Y → ℂ) (hy : y ≠ 0)
    (z : E → ℂ)
    (hz : z ≠ 0)
    (hzexp : ∀ e, z e =
      (∑ a : R, r a * lin a e) + (∑ a : U, ∑ b : Y, u a * y b * bil a b e)) :
    ∃ (i : R ⊕ U) (j : Y) (c : ℂ) (t : ({a : R ⊕ U // a ≠ i} ⊕ {b : Y // b ≠ j}) → ℂ),
      c ≠ 0 ∧ ∀ e, z e = c * MvPolynomial.eval t (linearPlusBilinearChart lin bil i j e) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hy (funext h)
  let weights : R ⊕ U → ℂ := Sum.elim r (fun a => u a * y j)
  obtain ⟨i,hi⟩ : ∃ i, weights i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hr (a : R) : r a = 0 := h (Sum.inl a)
    have hu (a : U) : u a = 0 := (mul_eq_zero.mp (h (Sum.inr a))).resolve_right hj
    exact hz (funext (fun e => by simp [hzexp,hr,hu]))
  let t : ({a : R ⊕ U // a ≠ i} ⊕ {b : Y // b ≠ j}) → ℂ :=
    Sum.elim (fun a => weights a.1 / weights i) (fun b => y b.1 / y j)
  have hEta := eval_projective_chart_coord i Sum.inl weights hi t (fun _ => rfl)
  have hY := eval_projective_chart_coord j Sum.inr y hj t (fun _ => rfl)
  refine ⟨i,j,weights i,t,hi,fun e => ?_⟩
  rw [hzexp,linearPlusBilinearChart,map_add,mul_add]
  simp only [map_sum,map_mul,MvPolynomial.eval_C,hEta,hY]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change r a * lin a e = weights i * (r a / weights i * lin a e)
    field_simp <;> ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change u a * y b * bil a b e =
      weights i * (u a * y j / weights i * (y b / y j) * bil a b e)
    field_simp <;> ring

#print axioms linear_plus_bilinear_directions_cover_by_polynomial_charts
end PPTRank
