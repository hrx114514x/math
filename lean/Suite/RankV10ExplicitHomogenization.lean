import Suite.RankV10HighGradeDehomogenizationStep

namespace PPTRank
open scoped BigOperators
open MvPolynomial
set_option maxHeartbeats 1500000

noncomputable def dehomAtOne {σ : Type*} :
    MvPolynomial (Option σ) ℂ →+* MvPolynomial σ ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 1 MvPolynomial.X)

/-- Any affine polynomial has a homogeneous lift of every prescribed
degree at least its total degree, with actual affine evaluation equal
to the original polynomial. -/
theorem explicit_high_degree_homogeneous_lift {σ : Type*} (p : MvPolynomial σ ℂ)
    (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ q : MvPolynomial (Option σ) ℂ, q.IsHomogeneous D ∧ dehomAtOne q = p := by
  classical
  let Q (e : σ →₀ ℕ) := X none ^ (D-e.degree) * rename some (monomial e (p.coeff e))
  have hm (e : σ →₀ ℕ) (he : e ∈ p.support) : (Q e).IsHomogeneous D := by
    have hdeg : e.degree ≤ D := (le_totalDegree he).trans hD
    have h₁ : (X none ^ (D-e.degree) : MvPolynomial (Option σ) ℂ).IsHomogeneous (D-e.degree) := by
      simpa using (isHomogeneous_X (R := ℂ) (none : Option σ)).pow (D-e.degree)
    have h₂ : (rename some (monomial e (p.coeff e))).IsHomogeneous e.degree :=
      (isHomogeneous_monomial (R := ℂ) (p.coeff e) rfl).rename_isHomogeneous
    simpa only [Nat.sub_add_cancel hdeg] using h₁.mul h₂
  have hcomp : dehomAtOne.comp (rename (R := ℂ) (some : σ → Option σ)).toRingHom =
      RingHom.id (MvPolynomial σ ℂ) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [dehomAtOne,RingHom.comp_apply]
  refine ⟨∑ e ∈ p.support, Q e,IsHomogeneous.sum _ _ _ hm,?_⟩
  rw [map_sum]
  conv_rhs => rw [as_sum p]
  apply Finset.sum_congr rfl
  intro e _
  have he : dehomAtOne (X none : MvPolynomial (Option σ) ℂ) = 1 := by
    change MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 1 MvPolynomial.X) (X none) = _
    simp only [MvPolynomial.eval₂Hom_X']
    rfl
  dsimp only [Q]
  rw [map_mul,map_pow,he,one_pow,one_mul]
  exact congrArg (fun B : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ => B (monomial e (p.coeff e))) hcomp

#print axioms explicit_high_degree_homogeneous_lift
end PPTRank
