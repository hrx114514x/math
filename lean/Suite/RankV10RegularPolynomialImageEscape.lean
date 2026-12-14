import Suite.RankV10ProductZeroDifferential
import Suite.RankV10CodimFactor
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open scoped Polynomial Topology
namespace PPTRank
set_option maxHeartbeats 2300000

/-- A genuine nonzero complex multivariate polynomial does not vanish on
any nonempty open set. A real interval on each complex affine line supplies
infinitely many roots of the univariate restriction. -/
theorem nonzero_mvPolynomial_has_nonzero_evaluation_in_open
    {I : Type*} [Fintype I] (P : MvPolynomial I ℂ) (hP : P ≠ 0)
    (U : Set (I → ℂ)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval x P ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  push_neg at hn
  apply hP
  apply MvPolynomial.funext
  intro w
  obtain ⟨v,hv⟩ := hne
  let u := w-v
  let F (t : ℝ) : I → ℂ := v + (t:ℂ) • u
  have hc : Continuous F := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hw0 : (0:ℝ) ∈ F ⁻¹' U := by simpa [F] using hv
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 hw0
  let p := restrictionToAffineLine v u P
  have hRoots : Set.Infinite {t : ℂ | p.IsRoot t} := by
    have hI : (Set.Ioo (-r) r).Infinite := Set.Ioo_infinite (by linarith)
    apply (hI.image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    change p.eval (t:ℂ) = 0
    rw [eval_restrictionToAffineLine]
    exact hn (F t) (hsub (by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] using ht))
  have hp := Polynomial.eq_zero_of_infinite_isRoot p hRoots
  have he := congrArg (Polynomial.eval 1) hp
  rw [Polynomial.eval_zero] at he
  change (restrictionToAffineLine v u P).eval 1 = 0 at he
  rw [eval_restrictionToAffineLine,one_smul,show v+u=w by dsimp [u]; abel] at he
  simpa only [map_zero] using he

/-- The algebraic differential used in the source is the actual strict
Fréchet derivative of the finite-dimensional bilinear Gram map. -/
theorem gram_bilinear_has_strict_differential
    {A B E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (p : A × B) :
    HasStrictFDerivAt (fun q : A × B => C q.1 q.2)
      (LinearMap.toContinuousLinearMap (productBilinearDifferential C p.1 p.2)) p := by
  let Bc : A →L[ℂ] B →L[ℂ] E :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp C)
  have h := Bc.isBoundedBilinearMap.hasStrictFDerivAt p
  convert h using 1
  apply ContinuousLinearMap.ext
  intro q
  change C q.1 p.2 + C p.1 q.2 = _
  rw [IsBoundedBilinearMap.deriv_apply]
  exact add_comm _ _

/-- A true surjective projected differential implies that the nearby
Gram image escapes every proper polynomial constraint on those
projected coordinates. This is a concrete inverse-function consequence,
not an assumed algebraic image dimension. -/
theorem gram_bilinear_surjective_projected_derivative_escapes_polynomial
    {A B E I : Type*} [Fintype I]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (p : A × B)
    (Q : E →L[ℂ] (I → ℂ))
    (hsurj : Function.Surjective (Q.toLinearMap.comp (productBilinearDifferential C p.1 p.2)))
    (P : MvPolynomial I ℂ) (hP : P ≠ 0) (U : Set (A × B)) (hU : U ∈ 𝓝 p) :
    ∃ u ∈ U, MvPolynomial.eval (Q (C u.1 u.2)) P ≠ 0 := by
  letI : CompleteSpace A := FiniteDimensional.complete ℂ A
  letI : CompleteSpace B := FiniteDimensional.complete ℂ B
  let G (u : A × B) : I → ℂ := Q (C u.1 u.2)
  have hG := Q.hasStrictFDerivAt.comp p (gram_bilinear_has_strict_differential C p)
  have hR : LinearMap.range (Q.comp (LinearMap.toContinuousLinearMap
      (productBilinearDifferential C p.1 p.2))).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hh := hG.map_nhds_eq_of_surj hR
  have hIm : G '' U ∈ 𝓝 (G p) := hh ▸ Filter.image_mem_map hU
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp hIm
  obtain ⟨w,hw,hn⟩ := nonzero_mvPolynomial_has_nonzero_evaluation_in_open P hP O ho ⟨G p,hp⟩
  obtain ⟨u,hu,rfl⟩ := hO hw
  exact ⟨u,hu,hn⟩

#print axioms nonzero_mvPolynomial_has_nonzero_evaluation_in_open
#print axioms gram_bilinear_has_strict_differential
#print axioms gram_bilinear_surjective_projected_derivative_escapes_polynomial
end PPTRank
