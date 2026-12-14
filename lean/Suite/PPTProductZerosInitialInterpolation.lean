import Mathlib.Algebra.MvPolynomial.CommRing
import Suite.PPTV24GrowingSeedActualFullSpark

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

variable {B : Type} [Fintype B] [LinearOrder B]

abbrev PencilOff (B : Type) [LT B] := {p : B × B // p.1 < p.2}
abbrev PencilLabels (B : Type) [LT B] := B ⊕ PencilOff B

def lineValue (d : B → ℝ) (i : B) (z : ℝ × ℝ) : ℝ :=
  z.1 + z.2 * d i + (d i)^2

def pencilPoint (d : B → ℝ) : PencilLabels B → ℝ × ℝ
  | .inl i => (-2*(d i)^2, d i)
  | .inr p => (d p.val.1*d p.val.2, -(d p.val.1+d p.val.2))

def singletonSecant (d : B → ℝ) (p : PencilOff B) (z : ℝ × ℝ) : ℝ :=
  z.1 + 2*(d p.val.1+d p.val.2)*z.2 - 2*d p.val.1*d p.val.2

theorem line_on_singleton (d : B → ℝ) (k i : B) :
    lineValue d k (pencilPoint d (.inl i)) = (d k-d i)*(d k+2*d i) := by
  simp [lineValue,pencilPoint]
  ring

theorem line_on_pair (d : B → ℝ) (k : B) (p : PencilOff B) :
    lineValue d k (pencilPoint d (.inr p)) = (d k-d p.val.1)*(d k-d p.val.2) := by
  simp [lineValue,pencilPoint]
  ring

theorem secant_at_first (d : B → ℝ) (p : PencilOff B) :
    singletonSecant d p (pencilPoint d (.inl p.val.1)) = 0 := by
  simp [singletonSecant,pencilPoint]
  ring

theorem secant_at_second (d : B → ℝ) (p : PencilOff B) :
    singletonSecant d p (pencilPoint d (.inl p.val.2)) = 0 := by
  simp [singletonSecant,pencilPoint]
  ring

theorem secant_at_own_pair (d : B → ℝ) (p : PencilOff B) :
    singletonSecant d p (pencilPoint d (.inr p)) =
      -(d p.val.1*d p.val.2) - 2*(d p.val.1+d p.val.2)^2 := by
  simp [singletonSecant,pencilPoint]
  ring

def pencilCardinalProduct (d : B → ℝ) : PencilLabels B → (ℝ × ℝ) → ℝ
  | .inl i => fun z => ∏ k ∈ Finset.univ.erase i, lineValue d k z
  | .inr p => fun z => singletonSecant d p z *
      ∏ k ∈ (Finset.univ.erase p.val.1).erase p.val.2, lineValue d k z

theorem pencil_product_diagonal (d : B → ℝ) (dp : ∀ k,0 < d k)
    (hd : Function.Injective d) (p : PencilLabels B) :
    pencilCardinalProduct d p (pencilPoint d p) ≠ 0 := by
  classical
  cases p with
  | inl i =>
    simp only [pencilCardinalProduct]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    rw [line_on_singleton]
    exact mul_ne_zero (sub_ne_zero.mpr (hd.ne (Finset.mem_erase.mp hk).1))
      (by linarith [dp k,dp i])
  | inr p =>
    simp only [pencilCardinalProduct]
    apply mul_ne_zero
    · rw [secant_at_own_pair]
      exact ne_of_lt (sub_neg.mpr ((neg_lt_zero.mpr (mul_pos (dp p.val.1) (dp p.val.2))).trans_le
        (mul_nonneg (by norm_num) (sq_nonneg _))))
    · apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      rw [line_on_pair]
      exact mul_ne_zero (sub_ne_zero.mpr (hd.ne (Finset.mem_erase.mp
        (Finset.mem_erase.mp hk).2).1)) (sub_ne_zero.mpr (hd.ne (Finset.mem_erase.mp hk).1))

private theorem pencil_pair_match {p q : PencilOff B}
    (h1 : q.val.1 = p.val.1 ∨ q.val.1 = p.val.2)
    (h2 : q.val.2 = p.val.1 ∨ q.val.2 = p.val.2) : q = p := by
  rcases h1 with a|a <;> rcases h2 with b|b
  · exact False.elim ((ne_of_lt q.property) (a.trans b.symm))
  · exact Subtype.ext (Prod.ext a b)
  · have h := q.property
    change q.val.1 < q.val.2 at h
    rw [a,b] at h
    exact False.elim ((not_lt_of_ge p.property.le) h)
  · exact False.elim ((ne_of_lt q.property) (a.trans b.symm))

theorem pencil_product_off_diagonal (d : B → ℝ) {p q : PencilLabels B} (hpq : p ≠ q) :
    pencilCardinalProduct d p (pencilPoint d q) = 0 := by
  classical
  cases p with
  | inl i =>
    simp only [pencilCardinalProduct]
    cases q with
    | inl j =>
      have hj : j ≠ i := fun h => hpq (congrArg Sum.inl h.symm)
      apply Finset.prod_eq_zero (i := j) (by simp [hj])
      rw [line_on_singleton,sub_self,zero_mul]
    | inr q =>
      by_cases h : q.val.1 = i
      · have h' : q.val.2 ≠ i := fun e => (ne_of_lt q.property) (h.trans e.symm)
        apply Finset.prod_eq_zero (i := q.val.2) (by simp [h'])
        rw [line_on_pair,sub_self,mul_zero]
      · apply Finset.prod_eq_zero (i := q.val.1) (by simp [h])
        rw [line_on_pair,sub_self,zero_mul]
  | inr p =>
    simp only [pencilCardinalProduct]
    cases q with
    | inl j =>
      by_cases h1 : j = p.val.1
      · rw [h1,secant_at_first,zero_mul]
      by_cases h2 : j = p.val.2
      · rw [h2,secant_at_second,zero_mul]
      have hz : (∏ k ∈ (Finset.univ.erase p.val.1).erase p.val.2,
          lineValue d k (pencilPoint d (.inl j))) = 0 := by
        apply Finset.prod_eq_zero (i := j) (by simp [h1,h2])
        rw [line_on_singleton,sub_self,zero_mul]
      rw [hz,mul_zero]
    | inr q =>
      have hp : q ≠ p := fun e => hpq (congrArg Sum.inr e.symm)
      have hz : (∏ k ∈ (Finset.univ.erase p.val.1).erase p.val.2,
          lineValue d k (pencilPoint d (.inr q))) = 0 := by
        by_cases a : q.val.1 = p.val.1 ∨ q.val.1 = p.val.2
        · have b : ¬(q.val.2 = p.val.1 ∨ q.val.2 = p.val.2) :=
            fun h => hp (pencil_pair_match a h)
          apply Finset.prod_eq_zero (i := q.val.2) (by simpa [Finset.mem_erase] using And.comm.mp (not_or.mp b))
          rw [line_on_pair,sub_self,mul_zero]
        · apply Finset.prod_eq_zero (i := q.val.1) (by simpa [Finset.mem_erase] using And.comm.mp (not_or.mp a))
          rw [line_on_pair,sub_self,zero_mul]
      rw [hz,mul_zero]

/-- At the literal h=0 configuration, cardinal affine products
interpolate independently at every singleton and pair. -/
theorem pencil_initial_cardinal_evaluation (d : B → ℝ)
    (dp : ∀ k,0 < d k) (hd : Function.Injective d) (p q : PencilLabels B) :
    pencilCardinalProduct d p (pencilPoint d q) /
      pencilCardinalProduct d p (pencilPoint d p) = if p = q then 1 else 0 := by
  classical
  by_cases e : p = q
  · subst q
    rw [if_pos rfl,div_self (pencil_product_diagonal d dp hd p)]
  · rw [if_neg e,pencil_product_off_diagonal d e,zero_div]

#print axioms pencil_initial_cardinal_evaluation
end
end LeanSuite.PPTSlot

