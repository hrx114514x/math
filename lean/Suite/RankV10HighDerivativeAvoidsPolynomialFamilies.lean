import Suite.RankV10RegularPolynomialImageEscape
import Suite.RankV10PolynomialImageAvoidance

open scoped InnerProductSpace BigOperators Topology
namespace PPTRank
set_option maxHeartbeats 2300000

/-- At a high-rank bilinear derivative, its image arbitrarily nearby
escapes any finite set of polynomially parametrized families with fewer
parameters than that rank. In particular, old projective normal charts
with one extra scalar parameter cannot exhaust a rank-(q+2) neighborhood. -/
theorem high_gram_derivative_image_escapes_lower_parameter_families
    {A B E : Type} {L : Type} [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (e : Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : A × B) (m : ℕ)
    (hr : m ≤ Module.finrank ℂ (LinearMap.range (productBilinearDifferential C p.1 p.2)))
    (I : L → Type) [∀ l, Fintype (I l)]
    (F : ∀ l, Fin (Module.finrank ℂ E) → MvPolynomial (I l) ℂ)
    (hd : ∀ l, Fintype.card (I l) < m)
    (U : Set (A × B)) (hU : U ∈ 𝓝 p) :
    ∃ u ∈ U, ∀ l t, e.equivFun (C u.1 u.2) ≠ fun k => MvPolynomial.eval t (F l k) := by
  classical
  let D := productBilinearDifferential C p.1 p.2
  let R := LinearMap.range D
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := R) hr
  let J : (Fin m → ℂ) →ₗ[ℂ] E := R.subtype.comp (Fintype.linearCombination ℂ v)
  have hJ : Function.Injective J :=
    Subtype.val_injective.comp hv.fintypeLinearCombination_injective
  obtain ⟨Q,hQ⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  have hQD : Function.Surjective (Q.comp D) := by
    intro w
    obtain ⟨u,hu⟩ := (Fintype.linearCombination ℂ v w).2
    refine ⟨u,?_⟩
    change Q (D u) = w
    rw [hu]
    exact DFunLike.congr_fun hQ w
  let Qc := LinearMap.toContinuousLinearMap Q
  let proj (l : L) (j : Fin m) : MvPolynomial (I l) ℂ :=
    ∑ k, MvPolynomial.C (Q (e k) j) * F l k
  choose g hg hvan using fun l => fewer_parameter_polynomial_image_has_equation (proj l)
    (by simpa only [Fintype.card_fin] using hd l)
  let G := ∏ l, g l
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hg l
  obtain ⟨u,hu,hn⟩ := gram_bilinear_surjective_projected_derivative_escapes_polynomial
    C p Qc hQD G hG U hU
  refine ⟨u,hu,fun l t he => hn ?_⟩
  have heval : (fun j => MvPolynomial.eval t (proj l j)) = Qc (C u.1 u.2) := by
    funext j
    have hb := congrArg (fun z => Q z j) (e.sum_repr (C u.1 u.2))
    change (Q (∑ k, e.repr (C u.1 u.2) k • e k)) j = Q (C u.1 u.2) j at hb
    rw [map_sum,Finset.sum_apply] at hb
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hb
    have hcoord (k) : e.repr (C u.1 u.2) k = MvPolynomial.eval t (F l k) := by
      rw [← e.equivFun_apply]
      exact congrFun he k
    change MvPolynomial.eval t (proj l j) = Q (C u.1 u.2) j
    rw [← hb]
    simp [proj,hcoord,mul_comm]
  change MvPolynomial.eval (Qc (C u.1 u.2)) (∏ l, g l) = 0
  rw [map_prod,←heval]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (hvan l t)

#print axioms high_gram_derivative_image_escapes_lower_parameter_families
end PPTRank
