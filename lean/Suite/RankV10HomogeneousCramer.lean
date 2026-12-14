import Suite.RankV10CramerGlue
import Suite.RankV10HomogeneousShift
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open scoped Matrix Polynomial
namespace PPTRank
open Matrix
set_option maxHeartbeats 1000000

/-- Determinant of an actual square submatrix whose entries all scale
linearly has exactly the same homogeneous degree as its order
(including zero determinant). -/
theorem determinant_scales_of_entries_scale
    {σ R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n (MvPolynomial σ R))
    (entry : ∀ i j, scaleAllPolyVars σ R (A i j) = Polynomial.X * Polynomial.C (A i j)) :
    scaleAllPolyVars σ R A.det = Polynomial.X ^ Fintype.card n * Polynomial.C A.det := by
  rw [RingHom.map_det]
  have he : A.map (scaleAllPolyVars σ R) = (Polynomial.X : (MvPolynomial σ R)[X]) • A.map Polynomial.C := by
    apply Matrix.ext
    intro i j
    exact entry i j
  change (A.map (scaleAllPolyVars σ R)).det = Polynomial.X ^ Fintype.card n * Polynomial.C A.det
  rw [he, Matrix.det_smul, RingHom.map_det Polynomial.C]
  all_goals rfl

/-- When maximal-minor coordinates agree, explicit homogeneous first-degree
matrix/column entries force the global polynomial quotient to be one
constant. The sole geometric premise is absence of a common irreducible
minor factor; generic full rank is used only to identify one nonzero minor. -/
theorem constant_cramer_coordinate_of_no_common_minor_factor
    {σ R n I : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Fintype n] [DecidableEq n]
    (A : I → Matrix n n (MvPolynomial σ R)) (b : I → n → MvPolynomial σ R)
    (j₀ : I) (k : n) (hne : (A j₀).det ≠ 0)
    (entry : ∀ s i j, scaleAllPolyVars σ R (A s i j) =
      Polynomial.X * Polynomial.C (A s i j))
    (col : ∀ s i, scaleAllPolyVars σ R (b s i) = Polynomial.X * Polynomial.C (b s i))
    (agree : ∀ s, (A j₀).det * (A s).cramer (b s) k =
      (A j₀).cramer (b j₀) k * (A s).det)
    (nodiv : ∀ p, Irreducible p → ∃ s, ¬p ∣ (A s).det) :
    ∃ c : R, ∀ s, (A s).cramer (b s) k = (A s).det * MvPolynomial.C c := by
  obtain ⟨v,hv⟩ := compatible_cramer_cross_products_have_global_coordinate
    (fun s => (A s).det) (fun s => (A s).cramer (b s) k) j₀ hne agree nodiv
  have he (i j : n) :
      scaleAllPolyVars σ R (((A j₀).updateCol k (b j₀)) i j) =
        Polynomial.X * Polynomial.C (((A j₀).updateCol k (b j₀)) i j) := by
    by_cases h : j = k
    · subst j
      simpa using col j₀ i
    · simpa [Matrix.updateCol_apply, h] using entry j₀ i j
  have hconst := constant_of_equal_degree_scaling_quotient (Fintype.card n)
    (A j₀).det ((A j₀).cramer (b j₀) k) v hne (hv j₀).symm
    (determinant_scales_of_entries_scale (A j₀) (entry j₀))
    (by simpa only [Matrix.cramer_apply] using determinant_scales_of_entries_scale _ he)
  exact ⟨_, fun s => (hv s).trans (congrArg ((A s).det * ·) hconst)⟩

#print axioms determinant_scales_of_entries_scale
#print axioms constant_cramer_coordinate_of_no_common_minor_factor
end PPTRank
