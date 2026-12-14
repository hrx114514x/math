import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Deterministic strengthening of the independent coordinate-selection
lemma in Pratt's high-moment sieve. Each hyperedge is the set of denominators
where a fixed prime occurs, and its weight is log p. A maximal weighted
hypergraph cut leaves at least half of every vertex's incident weight on
crossing edges, avoiding the random-selection argument. -/

namespace Pratt
open scoped BigOperators

noncomputable def momentCutWeight {α β : Type*} (E : β → Finset α)
    (w : β → ℝ) (c : α → Bool) (e : β) : ℝ := by
  classical
  exact if ∃ x ∈ E e, ∃ y ∈ E e, c x ≠ c y then w e else 0

theorem momentCut_exists {α β : Type*} [Fintype α] [DecidableEq α] (edges : Finset β)
    (E : β → Finset α) (w : β → ℝ)
    (hw : ∀ e ∈ edges, 0 ≤ w e)
    (hsupport : ∀ e ∈ edges, ∀ i ∈ E e, ∃ j ∈ E e, j ≠ i) :
    ∃ c : α → Bool, ∀ i : α,
      (∑ e ∈ edges with i ∈ E e, w e) ≤
        2 * (∑ e ∈ edges with i ∈ E e, momentCutWeight E w c e) := by
  classical
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image
    (Finset.univ : Finset (α → Bool))
    (fun c => ∑ e ∈ edges, momentCutWeight E w c e) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  let d := Function.update c i (!c i)
  have hmax := hc d (Finset.mem_univ d)
  have hfix (e : β) (hi : i ∉ E e) :
      momentCutWeight E w d e = momentCutWeight E w c e := by
    unfold momentCutWeight
    congr 1
    apply propext
    constructor <;> rintro ⟨x, hx, y, hy, hxy⟩ <;> refine ⟨x, hx, y, hy, ?_⟩
    · have hx' : x ≠ i := fun he => hi (he ▸ hx)
      have hy' : y ≠ i := fun he => hi (he ▸ hy)
      simpa [d, Function.update_of_ne hx', Function.update_of_ne hy'] using hxy
    · have hx' : x ≠ i := fun he => hi (he ▸ hx)
      have hy' : y ≠ i := fun he => hi (he ▸ hy)
      simpa [d, Function.update_of_ne hx', Function.update_of_ne hy'] using hxy
  have hlocal (e : β) (he : e ∈ edges) (hi : i ∈ E e) :
      w e ≤ momentCutWeight E w c e + momentCutWeight E w d e := by
    unfold momentCutWeight
    split
    · split <;> linarith [hw e he]
    · rename_i hnc
      obtain ⟨j, hj, hji⟩ := hsupport e he i hi
      have heq : c i = c j := by
        by_cases hh : c i = c j
        · exact hh
        · exact (hnc ⟨i, hi, j, hj, hh⟩).elim
      have hdc : d i ≠ d j := by
        dsimp [d]
        rw [Function.update_self, Function.update_of_ne hji, ← heq]
        cases c i <;> decide
      rw [if_pos ⟨i, hi, j, hj, hdc⟩]
      linarith
  have hdle :
      (∑ e ∈ edges with i ∈ E e, momentCutWeight E w d e) ≤
      (∑ e ∈ edges with i ∈ E e, momentCutWeight E w c e) := by
    rw [← Finset.sum_filter_add_sum_filter_not edges (fun e => i ∈ E e),
      ← Finset.sum_filter_add_sum_filter_not edges (fun e => i ∈ E e)] at hmax
    have hother :
        (∑ e ∈ edges with i ∉ E e, momentCutWeight E w d e) =
        (∑ e ∈ edges with i ∉ E e, momentCutWeight E w c e) :=
      Finset.sum_congr rfl (fun e he => hfix e (Finset.mem_filter.mp he).2)
    linarith
  calc
    _ ≤ ∑ e ∈ edges with i ∈ E e,
        (momentCutWeight E w c e + momentCutWeight E w d e) :=
      Finset.sum_le_sum (fun e he => hlocal e (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2)
    _ ≤ _ := by
      simpa only [Finset.sum_add_distrib, two_mul] using add_le_add_left hdle _

#print axioms momentCut_exists
end Pratt
