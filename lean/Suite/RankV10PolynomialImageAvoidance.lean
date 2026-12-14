import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext

open scoped Cardinal
namespace PPTRank

local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
set_option maxHeartbeats 1800000

/-- A polynomial image with strictly fewer affine parameters than target
coordinates is cut out by a nonzero target polynomial. The proof compares
transcendence degrees of the actual polynomial rings. -/
theorem fewer_parameter_polynomial_image_has_equation
    {I J : Type} [Fintype I] [Fintype J]
    (p : J → MvPolynomial I ℂ) (hd : Fintype.card I < Fintype.card J) :
    ∃ q : MvPolynomial J ℂ, q ≠ 0 ∧ ∀ t : I → ℂ,
      MvPolynomial.eval (fun j => MvPolynomial.eval t (p j)) q = 0 := by
  classical
  have hn : ¬ AlgebraicIndependent ℂ p := by
    intro h
    have hh := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
      Cardinal.mk_fintype] at hh
    norm_cast at hh
    omega
  change ¬ Function.Injective (MvPolynomial.aeval p : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ) at hn
  simp only [Function.Injective] at hn
  push_neg at hn
  obtain ⟨u,v,he,hne⟩ := hn
  refine ⟨u-v,sub_ne_zero.mpr hne,fun t => ?_⟩
  have hz : (MvPolynomial.aeval p : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ) (u-v) = 0 := by
    rw [map_sub,he,sub_self]
  have hw := congrArg (MvPolynomial.eval t) hz
  change (MvPolynomial.eval t) (MvPolynomial.eval₂Hom MvPolynomial.C p (u-v)) = _ at hw
  rw [MvPolynomial.map_eval₂Hom] at hw
  have hcomp : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id ℂ := by
    ext a
    exact MvPolynomial.eval_C a
  rw [hcomp,map_zero] at hw
  exact hw

/-- Finitely many such polynomial images miss a simultaneous affine point.
This is existence over the actual complex numbers, not a genericity axiom. -/
theorem avoids_finitely_many_low_parameter_polynomial_images
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (p : L → J → MvPolynomial I ℂ) (hd : Fintype.card I < Fintype.card J) :
    ∃ w : J → ℂ, ∀ l : L, ∀ t : I → ℂ, w ≠ fun j => MvPolynomial.eval t (p l j) := by
  classical
  choose q hq hvan using fun l => fewer_parameter_polynomial_image_has_equation (p l) hd
  let Q := ∏ l, q l
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  obtain ⟨w,hw⟩ : ∃ w : J → ℂ, MvPolynomial.eval w Q ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    exact hQ (MvPolynomial.funext (fun w => by rw [hn w,map_zero]))
  refine ⟨w,fun l t he => hw ?_⟩
  have hzero : MvPolynomial.eval w (q l) = 0 := by rw [he]; exact hvan l t
  change MvPolynomial.eval w (∏ l, q l) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ l) hzero

/-- Polynomial image avoidance with heterogeneous parameter spaces and an
additional nonvanishing polynomial condition on the chosen point. -/
theorem avoids_varying_low_parameter_images_with_open_condition
    {J L : Type} [Fintype J] [Fintype L]
    (I : L → Type) [∀ l, Fintype (I l)]
    (p : ∀ l, J → MvPolynomial (I l) ℂ)
    (hd : ∀ l, Fintype.card (I l) < Fintype.card J)
    (G : MvPolynomial J ℂ) (hG : G ≠ 0) :
    ∃ w : J → ℂ, MvPolynomial.eval w G ≠ 0 ∧
      ∀ l : L, ∀ t : I l → ℂ, w ≠ fun j => MvPolynomial.eval t (p l j) := by
  classical
  choose q hq hvan using fun l => fewer_parameter_polynomial_image_has_equation (p l) (hd l)
  let Q := G * ∏ l, q l
  have hQ : Q ≠ 0 := mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun l _ => hq l)
  obtain ⟨w,hw⟩ : ∃ w : J → ℂ, MvPolynomial.eval w Q ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    exact hQ (MvPolynomial.funext (fun w => by rw [hn w,map_zero]))
  have hv : MvPolynomial.eval w G * ∏ l, MvPolynomial.eval w (q l) ≠ 0 := by
    simpa only [Q,map_mul,map_prod] using hw
  refine ⟨w,(mul_ne_zero_iff.mp hv).1,fun l t he => (mul_ne_zero_iff.mp hv).2 ?_⟩
  have hzero : MvPolynomial.eval w (q l) = 0 := by rw [he]; exact hvan l t
  exact Finset.prod_eq_zero (Finset.mem_univ l) hzero

#print axioms fewer_parameter_polynomial_image_has_equation
#print axioms avoids_finitely_many_low_parameter_polynomial_images
#print axioms avoids_varying_low_parameter_images_with_open_condition
end PPTRank
