import Suite.RankV10CodimFactor
import Suite.RankV10HomogeneousCramer

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 1600000

/-- Simultaneous representative shift: the common rank-drop set being
covered by finitely many codimension-two subspaces suffices to make
each compatible homogeneous Cramer coordinate a single constant.
The matrix family and containment premise are both explicit, so
mere generic full rank is not enough. -/
theorem constant_cramer_coordinate_of_codim_two_rank_drop
    {σ n I J : Type*} [Fintype σ] [Fintype n] [DecidableEq n] [Fintype I]
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : J → Matrix n n (MvPolynomial σ ℂ)) (b : J → n → MvPolynomial σ ℂ)
    (j₀ : J) (k : n) (hne : (A j₀).det ≠ 0)
    (rankDrop : ∀ x, (∀ j, MvPolynomial.eval x (A j).det = 0) → ∃ i, x ∈ W i)
    (entry : ∀ s i j, scaleAllPolyVars σ ℂ (A s i j) =
      Polynomial.X * Polynomial.C (A s i j))
    (col : ∀ s i, scaleAllPolyVars σ ℂ (b s i) = Polynomial.X * Polynomial.C (b s i))
    (agree : ∀ s, (A j₀).det * (A s).cramer (b s) k =
      (A j₀).cramer (b j₀) k * (A s).det) :
    ∃ c : ℂ, ∀ s, (A s).cramer (b s) k = (A s).det * MvPolynomial.C c := by
  exact constant_cramer_coordinate_of_no_common_minor_factor A b j₀ k hne entry col agree
    (no_common_irreducible_factor_of_codim_two_union W codim (fun j => (A j).det) rankDrop)

#print axioms constant_cramer_coordinate_of_codim_two_rank_drop
end PPTRank
