import Suite.RankV10HomogeneousScaleEquivalence
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 2000000

private theorem scale_at_one {σ : Type*} :
    (Polynomial.evalRingHom 1).comp (scaleAllPolyVars σ ℂ) =
      RingHom.id (MvPolynomial σ ℂ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [scaleAllPolyVars,RingHom.comp_apply]
  · intro i
    simp [scaleAllPolyVars,RingHom.comp_apply]

/-- A factor of a nonzero homogeneous polynomial is homogeneous. This
deduces the statement from exact extreme degrees in the scaling ring. -/
theorem homogeneous_of_dvd_nonzero_homogeneous {σ : Type*}
    {f g : MvPolynomial σ ℂ} {d : ℕ} (hf : f ≠ 0)
    (hH : f.IsHomogeneous d) (hdiv : g ∣ f) :
    ∃ k, g.IsHomogeneous k := by
  obtain ⟨h,rfl⟩ := hdiv
  let a := scaleAllPolyVars σ ℂ g
  let b := scaleAllPolyVars σ ℂ h
  have hmul : a*b = Polynomial.X^d * Polynomial.C (g*h) := by
    simpa only [map_mul, a,b] using (isHomogeneous_iff_scale_all_variables _ _).mp hH
  have hz : a*b ≠ 0 :=
    hmul.symm ▸ mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (fun H => hf (Polynomial.C_injective (by simpa only [map_zero] using H)))
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hz).1
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hnd : a.natDegree + b.natDegree = d := by
    rw [← Polynomial.natDegree_mul ha hb,hmul,Polynomial.X_pow_mul_C,
      Polynomial.natDegree_C_mul_X_pow _ _ hf]
  have htd : a.natTrailingDegree + b.natTrailingDegree = d := by
    rw [← Polynomial.natTrailingDegree_mul ha hb,hmul,Polynomial.X_pow_mul_C,
      Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hf) (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natTrailingDegree_C,Polynomial.natTrailingDegree_X_pow,zero_add]
  have hk : a.natDegree = a.natTrailingDegree := by
    have h1 := a.natTrailingDegree_le_natDegree
    have h2 := b.natTrailingDegree_le_natDegree
    omega
  have hmono : a = Polynomial.X^a.natDegree * Polynomial.C (a.coeff a.natDegree) := by
    ext m
    rw [Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    rcases lt_trichotomy m a.natDegree with hl|he|hg
    · rw [if_neg hl.ne',Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hl)]
    · subst m
      simp
    · rw [if_neg hg.ne,Polynomial.coeff_eq_zero_of_natDegree_lt hg]
  have he := congrArg (Polynomial.evalRingHom 1) hmono
  have heva : Polynomial.eval 1 a = g := by
    change ((Polynomial.evalRingHom 1).comp (scaleAllPolyVars σ ℂ)) g = _
    rw [scale_at_one]
    rfl
  change Polynomial.eval 1 a = Polynomial.eval 1
    (Polynomial.X^a.natDegree * Polynomial.C (a.coeff a.natDegree)) at he
  rw [heva] at he
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,one_pow,
    Polynomial.eval_C,one_mul] at he
  refine ⟨a.natDegree,(isHomogeneous_iff_scale_all_variables _ _).mpr ?_⟩
  exact hmono.trans (by rw [← he])

#print axioms homogeneous_of_dvd_nonzero_homogeneous
end PPTRank
