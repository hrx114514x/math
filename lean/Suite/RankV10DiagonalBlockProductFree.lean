import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Complex.Basic

namespace PPTRank

/-- A nonzero product in the union of the literal matching rectangles
has both its factors supported on the same unique block. -/
theorem product_supported_on_diagonal_rectangles_has_single_block
    {K : Type*} {I J : K → Type*}
    (a : (Σ k, I k) → ℂ) (b : (Σ k, J k) → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (off : ∀ i j, i.1 ≠ j.1 → a i*b j=0) :
    ∃! k : K, (∀ i, i.1 ≠ k → a i=0) ∧
      (∀ j, j.1 ≠ k → b j=0) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact ha (funext h)
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by by_contra! h; exact hb (funext h)
  have he : i.1 = j.1 := by
    by_contra hn
    exact mul_ne_zero hi hj (off i j hn)
  refine ⟨i.1,⟨?_,?_⟩,?_⟩
  · intro u hu
    exact (mul_eq_zero.mp (off u j (by simpa only [←he] using hu))).resolve_right hj
  · intro v hv
    exact (mul_eq_zero.mp (off i v (Ne.symm hv))).resolve_left hi
  · intro k hk
    by_contra hk'
    exact hi (hk.1 i (Ne.symm hk'))

/-- Product-freeness is preserved by the direct sum on both tensor
factors. The input conditions are the precise diagonal block
membership and absence of off-block support. -/
theorem diagonal_rectangle_sum_of_product_free_subspaces_product_free
    {K : Type*} {I J : K → Type*}
    (S : ∀ k, Set ((I k × J k) → ℂ))
    (hS : ∀ k (a : I k → ℂ) (b : J k → ℂ), a ≠ 0 → b ≠ 0 →
      (fun p : I k × J k => a p.1*b p.2) ∉ S k)
    (a : (Σ k, I k) → ℂ) (b : (Σ k, J k) → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (off : ∀ i j, i.1 ≠ j.1 → a i*b j=0) :
    ¬ ∀ k, (fun p : I k × J k => a ⟨k,p.1⟩*b ⟨k,p.2⟩) ∈ S k := by
  classical
  intro h
  obtain ⟨k,hk,_⟩ := product_supported_on_diagonal_rectangles_has_single_block a b ha hb off
  refine hS k (fun u => a ⟨k,u⟩) (fun v => b ⟨k,v⟩) ?_ ?_ (h k)
  · intro he
    apply ha
    funext i
    obtain ⟨r,u⟩ := i
    by_cases hr : r=k
    · subst r
      exact congrFun he u
    · exact hk.1 ⟨r,u⟩ hr
  · intro he
    apply hb
    funext i
    obtain ⟨r,u⟩ := i
    by_cases hr : r=k
    · subst r
      exact congrFun he u
    · exact hk.2 ⟨r,u⟩ hr

#print axioms product_supported_on_diagonal_rectangles_has_single_block
#print axioms diagonal_rectangle_sum_of_product_free_subspaces_product_free
end PPTRank
