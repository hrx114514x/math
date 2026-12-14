import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace MatroidPrivateSlots
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- Exact weighted Hall inequalities for the random available-set problem in
    private_slots.tex §6. The hypotheses are about a checked deletion law;
    its construction by two-matroid intersection is not part of this lemma. -/
theorem availability_hall {E Ω : Type} [DecidableEq E] [DecidableEq Ω] [Fintype Ω]
    (G : Finset E) (x : E → ℚ) (μ : Ω → ℚ) (avail : Ω → E → Prop)
    [DecidableRel avail] (c r : ℚ)
    (hx : ∀ e ∈ G, 0 ≤ x e) (hμ : ∀ s, 0 ≤ μ s)
    (hμtotal : (∑ s : Ω, μ s) = 1)
    (hr : 0 < r) (hcr : 2*c+1/r ≤ 1)
    (hG : (∑ e ∈ G, x e) ≤ r)
    (hloss : ∀ s : Ω, (∑ e ∈ G.filter (fun e => ¬avail s e), x e) ≤ 1+c*r)
    (havail : ∀ e ∈ G, 1-c ≤ (∑ s ∈ Finset.univ.filter (fun s => avail s e), μ s))
    (A : Finset E) (hA : A ⊆ G) :
    (∑ e ∈ A, x e) / r ≤ (∑ s ∈ Finset.univ.filter (fun s => ∃ e ∈ A, avail s e), μ s) := by
  classical
  by_cases hA0 : A = ∅
  · simpa [hA0]
  by_cases hlarge : 1+c*r < ∑ e ∈ A, x e
  · have hh (s : Ω) : ∃ e ∈ A, avail s e := by
      by_contra! hno
      have hsub : A ⊆ G.filter (fun e => ¬avail s e) := by
        intro e he
        exact Finset.mem_filter.mpr ⟨hA he,hno e he⟩
      have hsum : (∑ e ∈ A, x e) ≤ ∑ e ∈ G.filter (fun e => ¬avail s e), x e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hx e (Finset.mem_filter.mp he).1)
      linarith [hloss s]
    have hfull : (Finset.univ.filter (fun s : Ω => ∃ e ∈ A, avail s e)) = Finset.univ := by
      ext s
      simp [hh s]
    rw [hfull, hμtotal]
    exact (div_le_iff₀ hr).mpr (by simpa using
      (Finset.sum_le_sum_of_subset_of_nonneg hA (fun e he _ => hx e he)).trans hG)
  · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
    have hsub : (Finset.univ.filter (fun s : Ω => avail s e)) ⊆
        (Finset.univ.filter (fun s : Ω => ∃ f ∈ A, avail s f)) := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, e, he, (Finset.mem_filter.mp hs).2⟩
    have hp : 1-c ≤ (∑ s ∈ Finset.univ.filter (fun s => ∃ f ∈ A, avail s f), μ s) :=
      (havail e (hA he)).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hμ s))
    have hsmall : (∑ e ∈ A, x e) / r ≤ c + 1/r := by
      apply (div_le_iff₀ hr).mpr
      have hrr : (1/r)*r=1 := div_mul_cancel₀ 1 hr.ne'
      have hs := le_of_not_gt hlarge
      rw [add_mul, hrr]
      linarith
    linarith

#print axioms availability_hall
end MatroidPrivateSlots
