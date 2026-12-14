import Suite.RankV10CommonShift
import Suite.RankV10CramerAgree

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 1600000

/-- Actual simultaneous constant representative from finite codimension-two
rank-drop data. A genuine shared fraction-field solution to homogeneous
linear sub-block equations is shown equal to one constant vector, which
then solves all original polynomial equations identically. The geometric
rank-drop cover is still an explicit hypothesis. -/
theorem shared_homogeneous_solution_is_constant_of_codim_two
    {σ n I J K : Type*} [Fintype σ] [Fintype n] [DecidableEq n] [Fintype I] [Field K]
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : J → Matrix n n (MvPolynomial σ ℂ)) (b : J → n → MvPolynomial σ ℂ)
    (j₀ : J) (hne : (A j₀).det ≠ 0)
    (rankDrop : ∀ x, (∀ j, MvPolynomial.eval x (A j).det = 0) → ∃ i, x ∈ W i)
    (entry : ∀ s i j, scaleAllPolyVars σ ℂ (A s i j) =
      Polynomial.X * Polynomial.C (A s i j))
    (col : ∀ s i, scaleAllPolyVars σ ℂ (b s i) = Polynomial.X * Polynomial.C (b s i))
    (f : MvPolynomial σ ℂ →+* K) (hf : Function.Injective f) (x : n → K)
    (sol : ∀ j, f.mapMatrix (A j) *ᵥ x = f ∘ b j) :
    ∃ c : n → ℂ, (∀ k, x k = f (MvPolynomial.C (c k))) ∧
      ∀ j, A j *ᵥ (fun k => MvPolynomial.C (c k)) = b j := by
  classical
  have hc (k : n) : ∃ c : ℂ,
      ∀ j, (A j).cramer (b j) k = (A j).det * MvPolynomial.C c :=
    constant_cramer_coordinate_of_codim_two_rank_drop W codim A b j₀ k hne rankDrop entry col
      (fun j => cramer_cross_products_of_shared_solution f hf A b x sol j₀ j k)
  choose c hc using hc
  have he (k : n) : x k = f (MvPolynomial.C (c k)) := by
    have hnum : f ((A j₀).cramer (b j₀) k) = f ((A j₀).det) * x k := by
      rw [Matrix.cramer_apply, RingHom.map_det]
      have hm : f.mapMatrix ((A j₀).updateCol k (b j₀)) =
          (f.mapMatrix (A j₀)).updateCol k (f ∘ b j₀) := Matrix.map_updateCol f
      rw [hm, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
        cramer_num_eq_minor_times_coordinate _ x _ (sol j₀), ← RingHom.map_det]
    rw [hc k j₀, map_mul] at hnum
    exact (mul_left_cancel₀ (fun hz => hne (hf (hz.trans (map_zero f).symm))) hnum).symm
  refine ⟨c,he,fun j => ?_⟩
  funext k
  apply hf
  rw [RingHom.map_mulVec]
  have hx : f ∘ (fun k => MvPolynomial.C (c k)) = x := funext fun i => (he i).symm
  rw [hx]
  change (f.mapMatrix (A j) *ᵥ x) k = (f ∘ b j) k
  exact congrFun (sol j) k

#print axioms shared_homogeneous_solution_is_constant_of_codim_two
end PPTRank
