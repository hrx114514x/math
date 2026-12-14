import Suite.RankV10AffineJetInterpolation
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic

namespace PPTRank
open scoped Polynomial
set_option maxHeartbeats 1800000

/-- Restrict a literal affine two-variable polynomial to an affine
line without approximating its coefficients. -/
noncomputable def restrictAffineLinePolynomial (u v : Fin 2 → ℂ) :
    MvPolynomial (Fin 2) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.X*Polynomial.C (v i))

theorem eval_restrict_affine_line_polynomial (u v : Fin 2 → ℂ) (s : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    (restrictAffineLinePolynomial u v f).eval s = MvPolynomial.eval (u+s • v) f := by
  let R := (Polynomial.evalRingHom s).comp (restrictAffineLinePolynomial u v)
  have h : R = MvPolynomial.eval (u+s • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [R,restrictAffineLinePolynomial,RingHom.comp_apply]
    · intro i
      simp [R,restrictAffineLinePolynomial,RingHom.comp_apply,smul_eq_mul]
      exact mul_comm _ _
  exact congrArg (fun e : MvPolynomial (Fin 2) ℂ →+* ℂ => e f) h

/-- Every polynomial in order-k multivariate point ideal restricts to
a polynomial divisible by the actual k-th power of the root factor.
This is the multiplicity inequality used on a projective line. -/
theorem point_power_restrict_has_line_root_factor
    (u v : Fin 2 → ℂ) (t : ℂ) (k : ℕ) (f : MvPolynomial (Fin 2) ℂ)
    (hf : f ∈ (affineJetPointIdeal (u+t • v))^k) :
    (Polynomial.X-Polynomial.C t)^k ∣ restrictAffineLinePolynomial u v f := by
  let R := restrictAffineLinePolynomial u v
  let m := affineJetPointIdeal (u+t • v)
  let J : Ideal ℂ[X] := Ideal.span {Polynomial.X-Polynomial.C t}
  have hR : m.map R ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change R p ∈ J
    rw [Ideal.mem_span_singleton]
    apply Polynomial.dvd_iff_isRoot.mpr
    change (restrictAffineLinePolynomial u v p).eval t = 0
    rw [eval_restrict_affine_line_polynomial]
    exact hp
  have hh := Ideal.mem_map_of_mem R hf
  rw [Ideal.map_pow] at hh
  have h := (pow_le_pow_left' hR k) hh
  change restrictAffineLinePolynomial u v f ∈ J^k at h
  rw [show J^k = Ideal.span {(Polynomial.X-Polynomial.C t)^k} from Ideal.span_singleton_pow _ _,
    Ideal.mem_span_singleton] at h
  exact h

#print axioms eval_restrict_affine_line_polynomial
#print axioms point_power_restrict_has_line_root_factor
end PPTRank
