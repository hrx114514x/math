import Suite.FranklJoinGrid
import Suite.FranklPoonenQuotient
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace FranklSharpAndScope
open Finset

/-- A genuine nonempty union-closed family that cannot be a join-grid image:
the family has two incomparable minimal words and therefore no least word. -/
def nonGrid : Finset (Finset (Fin 2)) := {{0}, {1}, {0,1}}

theorem nonGrid_closed : FranklPoonenQuotient.UnionClosed nonGrid := by
  unfold FranklPoonenQuotient.UnionClosed
  native_decide

theorem nonGrid_no_least : ¬ ∃ B ∈ nonGrid, ∀ A ∈ nonGrid, B ⊆ A := by
  native_decide

theorem join_grid_image_has_least {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
    (n : I → ℕ) (F : FranklJoinGrid.Grid n → Finset T)
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) :
    ∃ B ∈ Finset.univ.image F, ∀ A ∈ Finset.univ.image F, B ⊆ A := by
  let z : FranklJoinGrid.Grid n := fun i => ⟨0, Nat.zero_lt_succ _⟩
  refine ⟨F z, mem_image.mpr ⟨z,mem_univ _,rfl⟩,?_⟩
  intro A hA
  obtain ⟨a,_,rfl⟩ := mem_image.mp hA
  have hza : z ≤ a := fun i => Nat.zero_le _
  have hh := hF z a
  rw [sup_eq_right.mpr hza] at hh
  rw [hh]
  exact subset_union_left

theorem nonGrid_not_join_grid {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (F : FranklJoinGrid.Grid n → Finset (Fin 2))
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) :
    Finset.univ.image F ≠ nonGrid := by
  intro h
  exact nonGrid_no_least (h ▸ join_grid_image_has_least n F hF)

/-- The derivative at zero of the one-point construction for arbitrary r in
chains/exact.md §6, not merely its numerical values for finitely many arities. -/
theorem sharp_poly_deriv (r : ℕ) (p : ℝ) :
    HasDerivAt (fun a : ℝ => (1-p+a/2)^r-(1-p-a/2)^r)
      ((r : ℝ)*(1-p)^(r-1)) 0 := by
  have ha : HasDerivAt (fun a : ℝ => 1-p+a/2) (1/2) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).div_const (2:ℝ)).const_add (1-p))
  have hb : HasDerivAt (fun a : ℝ => 1-p-a/2) (-(1/2)) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).div_const (2:ℝ)).const_sub (1-p))
  convert (ha.pow r).sub (hb.pow r) using 1
  simp
  ring

end FranklSharpAndScope

#print axioms FranklSharpAndScope.nonGrid_not_join_grid
#print axioms FranklSharpAndScope.sharp_poly_deriv
