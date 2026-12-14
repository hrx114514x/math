import Suite.PartiteTieColor
import Mathlib.Data.Fintype.EquivFin

namespace LeanSuite.PartiteVectorMoment
open FKS

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A coloring of the ties using exactly the smaller available index type.
Every nonempty fiber is a clique, and unused indices are allowed. -/
theorem minimum_tie_grouping (edges : E → Finset V) (h : E → ℝ)
    (s ties : Finset E) (f r : E) (hr : r ∈ ties)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e) (hfpos : 0 < h f)
    (hs : MaximalWeight edges h s)
    (hb : ∀ e ∈ ties, f ∈ blockers edges s e)
    (ht : ∀ e ∈ ties, 2*loss edges s h e = h f) :
    ∃ color : {e // e ∈ ties} → Fin (min (edges f).card ((edges r).card+1)),
      ∀ a b, color a = color b → ¬ Disjoint (edges a.1) (edges b.1) := by
  classical
  by_cases hle : (edges f).card ≤ (edges r).card+1
  · rw [min_eq_left hle]
    have meet (e : E) (he : e ∈ ties) : ¬ Disjoint (edges f) (edges e) :=
      fun hde => (Finset.mem_filter.mp (hb e he)).2 hde.symm
    obtain ⟨c,hc⟩ := common_pivot_coloring edges ties (edges f) meet
    have card : Fintype.card {v // v ∈ edges f} = (edges f).card := by simp
    let eq := Fintype.equivFinOfCardEq card
    exact ⟨fun a => eq (c a), fun a b he => hc a b (eq.injective he)⟩
  · rw [min_eq_right (le_of_not_ge hle)]
    obtain ⟨c,hc⟩ := chosen_tie_coloring edges h s ties f r hr hedge hh hfpos hs hb ht
    have card : Fintype.card (Option {v // v ∈ edges r}) = (edges r).card+1 := by simp
    let eq := Fintype.equivFinOfCardEq card
    exact ⟨fun a => eq (c a), fun a b he => hc a b (eq.injective he)⟩

/-- Number of uniform retention choices for which one fixed tie is not
retained, allowing empty groups. -/
theorem unretained_choice_count {n : ℕ} (chosen : Fin n) :
    (Finset.univ.filter fun trial : Fin n => trial ≠ chosen).card = n-1 := by
  have eq : Finset.univ.filter (fun trial : Fin n => trial ≠ chosen) =
      Finset.univ.erase chosen := by ext trial; simp
  rw [eq, Finset.card_erase_of_mem (Finset.mem_univ chosen), Finset.card_univ, Fintype.card_fin]

#print axioms minimum_tie_grouping
#print axioms unretained_choice_count
end LeanSuite.PartiteVectorMoment
