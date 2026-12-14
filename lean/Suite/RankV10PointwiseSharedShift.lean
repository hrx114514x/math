import Suite.RankV10CommonShift
import Suite.RankV10CramerAgree

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Agreement on one nonempty polynomial basic open is enough for
literal equality of the two multivariate polynomials. -/
theorem polynomial_eq_of_agree_on_basic_open {σ : Type*}
    (p q d : MvPolynomial σ ℂ) (hd : d ≠ 0)
    (h : ∀ z, MvPolynomial.eval z d ≠ 0 → MvPolynomial.eval z p = MvPolynomial.eval z q) :
    p = q := by
  have hprod : (p-q)*d=0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_sub,map_zero]
    by_cases hz : MvPolynomial.eval z d = 0
    · rw [hz,mul_zero]
    · rw [h z hz,sub_self,zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hd)

/-- Cramer numerators commute with a coefficient ring hom, including
any concrete evaluation of the parameters. -/
theorem map_cramer_numerator {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S) (A : Matrix n n R)
    (b : n → R) (k : n) :
    f (A.cramer b k) = (f.mapMatrix A).cramer (f ∘ b) k := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,RingHom.map_det]
  exact congrArg Matrix.det (Matrix.map_updateCol f)

/-- Pointwise shared solvability outside a fixed nonzero maximal minor is
enough for one constant vector that works identically on the whole
parameter space, including at exceptional directions. No shared
fraction-field solution is assumed. The finite codimension-two rank
drop cover is explicit. -/
theorem constant_shared_solution_of_pointwise_solvability_and_codim_two
    {σ n I J : Type*} [Fintype σ] [Fintype n] [DecidableEq n] [Fintype I]
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : J → Matrix n n (MvPolynomial σ ℂ)) (b : J → n → MvPolynomial σ ℂ)
    (j₀ : J) (hne : (A j₀).det ≠ 0)
    (rankDrop : ∀ x, (∀ j, MvPolynomial.eval x (A j).det = 0) → ∃ i, x ∈ W i)
    (entry : ∀ s i j, scaleAllPolyVars σ ℂ (A s i j) =
      Polynomial.X * Polynomial.C (A s i j))
    (col : ∀ s i, scaleAllPolyVars σ ℂ (b s i) = Polynomial.X * Polynomial.C (b s i))
    (sol : ∀ z, MvPolynomial.eval z (A j₀).det ≠ 0 →
      ∃ x : n → ℂ, ∀ j, (MvPolynomial.eval z).mapMatrix (A j) *ᵥ x = MvPolynomial.eval z ∘ b j) :
    ∃ c : n → ℂ, ∀ j, A j *ᵥ (fun k => MvPolynomial.C (c k)) = b j := by
  classical
  have hnum (z : σ → ℂ) (x : n → ℂ) (j : J)
      (hs : (MvPolynomial.eval z).mapMatrix (A j) *ᵥ x = MvPolynomial.eval z ∘ b j)
      (k : n) :
      MvPolynomial.eval z ((A j).cramer (b j) k) = MvPolynomial.eval z (A j).det * x k := by
    rw [map_cramer_numerator, Matrix.cramer_eq_adjugate_mulVec,
      cramer_num_eq_minor_times_coordinate _ x _ hs, RingHom.map_det]
  have hagree (j : J) (k : n) :
      (A j₀).det * (A j).cramer (b j) k = (A j₀).cramer (b j₀) k * (A j).det := by
    apply polynomial_eq_of_agree_on_basic_open _ _ (A j₀).det hne
    intro z hz
    obtain ⟨x,hx⟩ := sol z hz
    rw [map_mul,map_mul,hnum z x j (hx j) k,hnum z x j₀ (hx j₀) k]
    ring
  have hc (k : n) : ∃ c : ℂ,
      ∀ j, (A j).cramer (b j) k = (A j).det * MvPolynomial.C c :=
    constant_cramer_coordinate_of_codim_two_rank_drop W codim A b j₀ k hne rankDrop entry col
      (fun j => hagree j k)
  choose c hc using hc
  refine ⟨c,fun j => ?_⟩
  funext k
  apply polynomial_eq_of_agree_on_basic_open _ _ (A j₀).det hne
  intro z hz
  obtain ⟨x,hx⟩ := sol z hz
  have he (k : n) : c k = x k := by
    have h := hnum z x j₀ (hx j₀) k
    rw [hc k j₀,map_mul,MvPolynomial.eval_C] at h
    exact mul_left_cancel₀ hz h
  rw [RingHom.map_mulVec]
  have hv : MvPolynomial.eval z ∘ (fun k => MvPolynomial.C (c k)) = x := by
    funext i
    simpa using he i
  rw [hv]
  change ((MvPolynomial.eval z).mapMatrix (A j) *ᵥ x) k = (MvPolynomial.eval z ∘ b j) k
  exact congrFun (hx j) k

#print axioms polynomial_eq_of_agree_on_basic_open
#print axioms map_cramer_numerator
#print axioms constant_shared_solution_of_pointwise_solvability_and_codim_two
end PPTRank
