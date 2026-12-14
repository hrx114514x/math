import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Polynomial.Basic

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 1000000

/-- The actual polynomial map sending each original variable xᵢ to txᵢ. -/
noncomputable def scaleAllPolyVars (σ R : Type*) [CommRing R] :
    MvPolynomial σ R →+* (MvPolynomial σ R)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.X * Polynomial.C (MvPolynomial.X i))

/-- Specializing the scaling variable to zero keeps only the original
constant coefficient. -/
theorem scaleAllPolyVars_at_zero (σ R : Type*) [CommRing R] :
    (Polynomial.evalRingHom 0).comp (scaleAllPolyVars σ R) =
      (MvPolynomial.C : R →+* MvPolynomial σ R).comp MvPolynomial.constantCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [scaleAllPolyVars, RingHom.comp_apply]
  · intro i
    simp [scaleAllPolyVars, RingHom.comp_apply]

/-- A global polynomial quotient of equally homogeneous numerator and
nonzero denominator is constant. Homogeneity is stated as the exact
scaling identity in the ambient multivariate polynomial ring, not
a topological extension or a supposition that the quotient is constant. -/
theorem constant_of_equal_degree_scaling_quotient
    {σ R : Type*} [CommRing R] [IsDomain R] (k : ℕ)
    (den num value : MvPolynomial σ R) (hden : den ≠ 0)
    (eqn : den * value = num)
    (dscale : scaleAllPolyVars σ R den = Polynomial.X ^ k * Polynomial.C den)
    (nscale : scaleAllPolyVars σ R num = Polynomial.X ^ k * Polynomial.C num) :
    value = MvPolynomial.C (MvPolynomial.constantCoeff value) := by
  have h := congrArg (scaleAllPolyVars σ R) eqn
  rw [map_mul, dscale,nscale] at h
  have hfac : (Polynomial.X ^ k * Polynomial.C den :
      (MvPolynomial σ R)[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Polynomial.C_ne_zero.mpr hden)
  have hv : scaleAllPolyVars σ R value = Polynomial.C value := by
    apply mul_left_cancel₀ hfac
    calc
      (Polynomial.X^k * Polynomial.C den) * scaleAllPolyVars σ R value =
        Polynomial.X^k * Polynomial.C num := h
      _ = _ := by rw [←eqn, map_mul,mul_assoc]
  have h0 := congrArg (Polynomial.evalRingHom (R := MvPolynomial σ R) 0) hv
  change ((Polynomial.evalRingHom 0).comp (scaleAllPolyVars σ R)) value =
    Polynomial.eval 0 (Polynomial.C value) at h0
  rw [scaleAllPolyVars_at_zero, RingHom.comp_apply, Polynomial.eval_C] at h0
  exact h0.symm

#print axioms scaleAllPolyVars_at_zero
#print axioms constant_of_equal_degree_scaling_quotient
end PPTRank
