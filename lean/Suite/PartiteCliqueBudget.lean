import Suite.PartiteArithmetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace LeanSuite.PartiteVectorMoment

/-- Exact weighted Cauchy inequality at a unit-capacity vertex, including
zero-weight incident edges. -/
theorem unit_capacity_vertex_square {β : Type*} [Fintype β]
    (x g : β → ℝ) (active : β → Prop) [DecidablePred active]
    (hx : ∀ e, 0 ≤ x e)
    (cap : (∑ e, if active e then x e else 0) ≤ 1) :
    (∑ e, if active e then g e * x e else 0)^2 ≤
      (∑ e, if active e then g e * (g e * x e) else 0) := by
  let f (e : β) := if active e then g e * x e else 0
  let a (e : β) := if active e then x e else 0
  let b (e : β) := if active e then g e * (g e * x e) else 0
  have ha (e : β) : 0 ≤ a e := by unfold a; split <;> simp [hx]
  have hb (e : β) : 0 ≤ b e := by
    unfold b
    split
    · rw [← mul_assoc, ← pow_two]
      exact mul_nonneg (sq_nonneg _) (hx _)
    · rfl
  have hab (e : β) : (f e)^2 = a e * b e := by
    by_cases h : active e <;> simp [f,a,b,h] <;> ring
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := Finset.univ)
    (f := a) (g := b) (r := f) (fun e _ => ha e) (fun e _ => hb e) (fun e _ => hab e)
  calc
    _ ≤ (∑ e, a e) * (∑ e, b e) := hs
    _ ≤ ∑ e, b e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right cap (Finset.sum_nonneg fun e _ => hb e)

/-- Aggregate the exact vertex-level inequalities over any chosen set of
points. Each edge is counted once per incident point in that set. -/
theorem incidence_capacity_budget {β V : Type*} [Fintype β] [DecidableEq V]
    (x g : β → ℝ) (E : β → Finset V) (P : Finset V)
    (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v ∈ P, (∑ e, if v ∈ E e then x e else 0) ≤ 1) :
    (∑ v ∈ P, (∑ e, if v ∈ E e then g e * x e else 0)^2) ≤
      ∑ e, ((P ∩ E e).card : ℝ) * (g e * (g e * x e)) := by
  calc
    _ ≤ ∑ v ∈ P, ∑ e, if v ∈ E e then g e * (g e * x e) else 0 :=
      Finset.sum_le_sum fun v hv => unit_capacity_vertex_square x g (fun e => v ∈ E e) hx (cap v hv)
    _ = ∑ e, ∑ v ∈ P, if v ∈ E e then g e * (g e * x e) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      have hp : P.filter (fun v => v ∈ E e) = P ∩ E e := by ext v; simp
      rw [hp, Finset.sum_const, nsmul_eq_mul]

/-- On sets meeting each edge in exactly k fewer points, the weighted
incidence budget is Y + (1-k)G; k = 4 is the outside-point case. -/
theorem incidence_capacity_shifted_budget {β V : Type*} [Fintype β] [DecidableEq V]
    (x g : β → ℝ) (E : β → Finset V) (P : Finset V) (k : ℕ)
    (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v ∈ P, (∑ e, if v ∈ E e then x e else 0) ≤ 1)
    (count : ∀ e, (P ∩ E e).card + k = (E e).card)
    (denom : ∀ e, (((E e).card : ℝ)-1) * g e = 1) :
    (∑ v ∈ P, (∑ e, if v ∈ E e then g e * x e else 0)^2) ≤
      (∑ e, g e * x e) + (1-(k : ℝ)) * (∑ e, g e * (g e * x e)) := by
  apply (incidence_capacity_budget x g E P hx cap).trans_eq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have carde : ((P ∩ E e).card : ℝ) = ((E e).card : ℝ)-(k:ℝ) := by
    have q : ((P ∩ E e).card : ℝ) + (k:ℝ) = ((E e).card : ℝ) := by exact_mod_cast count e
    linarith
  rw [carde]
  calc
    _ = ((((E e).card : ℝ)-1)*g e)*(g e*x e) +
        (1-(k:ℝ))*(g e*(g e*x e)) := by ring
    _ = _ := by rw [denom e, one_mul]

/-- The complete aggregation of the four transversal estimates plus the
remaining vertices. The total and outside bounds are the summed
unit-capacity inequalities weighted by actual vertex multiplicity. -/
theorem clique_budget_from_four_moments
    (Y G d R : ℝ) (L : Fin 4 → ℝ)
    (hY : 0 ≤ Y) (hd : 0 ≤ d) (hG : G ≤ Y/3)
    (partition : Y^2+d = (∑ i, L i)+R)
    (moments : ∀ i, L i ≤ d+(max (2/3-Y) 0)^2)
    (outside : R ≤ Y-3*G)
    (whole : Y^2+d ≤ Y+G) :
    Y ≤ 1 ∧ G-d ≤ (1-Y)/3 := by
  have hL := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => moments i)
  norm_num [Finset.sum_const, nsmul_eq_mul] at hL
  apply PartiteArithmetic.four_transversal_scalar Y G d hY hd hG
  · nlinarith only [whole]
  · nlinarith only [partition, outside, hL]

#print axioms unit_capacity_vertex_square
#print axioms clique_budget_from_four_moments
#print axioms incidence_capacity_budget
#print axioms incidence_capacity_shifted_budget
end LeanSuite.PartiteVectorMoment
