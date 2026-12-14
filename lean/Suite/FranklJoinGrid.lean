import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

namespace FranklJoinGrid
open Finset
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section

variable {A T : Type*} [Fintype A] [SemilatticeSup A] [DecidableEq T]

/-- An absent ground element is either never absent, or its absence locus is
a principal lower ideal. On a product of chains this is exactly a rectangle. -/
theorem absence_rectangle (F : A → Finset T)
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) (t : T) :
    (∀ a, t ∈ F a) ∨ ∃ u, ∀ a, t ∉ F a ↔ a ≤ u := by
  by_cases h : ∀ a, t ∈ F a
  · exact Or.inl h
  right
  push_neg at h
  let S := Finset.univ.filter (fun a : A => t ∉ F a)
  have hs : S.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let u := S.sup' hs id
  have hu : t ∉ F u := by
    exact Finset.sup'_induction hs id (p := fun a => t ∉ F a)
      (by intro x hx y hy; rw [hF]; simp [hx,hy])
      (fun a ha => (mem_filter.mp ha).2)
  have hmono : Monotone F := by
    intro x y hxy
    have hh := hF x y
    rw [sup_eq_right.mpr hxy] at hh
    exact hh.symm ▸ subset_union_left
  refine ⟨u, fun a => ⟨fun ha => ?_, fun ha hat => hu (hmono ha hat)⟩⟩
  exact Finset.le_sup' id (mem_filter.mpr ⟨mem_univ a,ha⟩)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The product of nonempty finite chains, encoded with a last coordinate n i. -/
abbrev Grid (n : I → ℕ) := (i : I) → Fin (n i + 1)

def topPoint (n : I → ℕ) : Grid n := fun i => ⟨n i, Nat.lt_succ_self _⟩

theorem at_most_top (n : I → ℕ) (x : Grid n) : x ≤ topPoint n :=
  fun i => Nat.le_of_lt_succ (x i).isLt

theorem single_axis_cut (n : I → ℕ) (F : Grid n → Finset T)
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) (hinj : Function.Injective F)
    (i : I) (k : ℕ) (hk : k < n i) :
    ∃ t, ∀ x, t ∉ F x ↔ (x i).val ≤ k := by
  let l : Grid n := Function.update (topPoint n) i ⟨k, by omega⟩
  let r : Grid n := Function.update (topPoint n) i ⟨k+1, by omega⟩
  have hki : (l i).val = k := by simp [l]
  have hri : (r i).val = k+1 := by simp [r]
  have hlr : l ≤ r := by
    intro j
    by_cases hji : j = i
    · subst j
      change (l i).val ≤ (r i).val
      omega
    · simp [l, r, Function.update_of_ne hji]
  have hmono : Monotone F := by
    intro x y hxy
    have hh := hF x y
    rw [sup_eq_right.mpr hxy] at hh
    exact hh.symm ▸ subset_union_left
  have hne : F l ≠ F r := by
    intro hh
    have hh' := congrArg (fun x : Grid n => (x i).val) (hinj hh)
    change (l i).val = (r i).val at hh'
    omega
  have hproper : ¬ F r ⊆ F l := fun hh => hne (Subset.antisymm (hmono hlr) hh)
  obtain ⟨t, htr, htl⟩ := Finset.not_subset.mp hproper
  refine ⟨t, ?_⟩
  rcases absence_rectangle F hF t with h | ⟨u, hu⟩
  · exact (htl (h l)).elim
  have hlu := (hu l).mp htl
  have hru : ¬ r ≤ u := fun h => (hu r).mpr h htr
  have hui : (u i).val = k := by
    have hlo : (l i).val ≤ (u i).val := hlu i
    have hupper : (u i).val < (r i).val := by
      apply lt_of_not_ge
      intro hh
      apply hru
      intro j
      by_cases hji : j = i
      · subst j
        exact hh
      · have hj := hlu j
        simpa [l, r, Function.update_of_ne hji] using hj
    omega
  intro x
  rw [hu x]
  refine ⟨fun hx => by have h := hx i; change (x i).val ≤ (u i).val at h; omega, ?_⟩
  intro hx j
  by_cases hji : j = i
  · subst j
    change (x i).val ≤ (u i).val
    omega
  · apply (at_most_top n x j).trans
    have hh := hlu j
    simpa [l, Function.update_of_ne hji] using hh

end
end FranklJoinGrid

#print axioms FranklJoinGrid.absence_rectangle
#print axioms FranklJoinGrid.single_axis_cut
