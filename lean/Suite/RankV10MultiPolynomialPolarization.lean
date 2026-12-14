import Suite.RankV10PolynomialPolarization

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 1600000

/-- In arbitrary finitely many coordinates, real evaluations determine
a complex multivariate polynomial. Extend to complex evaluations one
coordinate at a time using a genuine univariate restriction. -/
theorem multivariate_polynomial_zero_of_all_real_evaluations
    {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    (h : ∀ x : σ → ℝ, MvPolynomial.eval (fun i => (x i:ℂ)) P = 0) : P = 0 := by
  classical
  have hstep (S : Finset σ) : ∀ x : σ → ℂ, (∀ i ∉ S, (x i).im = 0) →
      MvPolynomial.eval x P = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have he : (fun i => ((x i).re:ℂ)) = x := by
        funext i
        exact Complex.ext (by simp) (by simp [hx i])
      rw [← he]
      exact h _
    | @insert j S _ ih =>
      intro x hx
      let y := Function.update x j 0
      let d : σ → ℂ := Pi.single j 1
      let Q := restrictionToAffineLine y d P
      have hQ : Q = 0 := by
        apply Classical.byContradiction
        intro hne
        obtain ⟨t,ht⟩ := exists_real_eval_ne_zero Q hne
        apply ht
        rw [show Q.eval (t:ℂ) = MvPolynomial.eval (y + (t:ℂ) • d) P from
          eval_restrictionToAffineLine P y d t]
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          simp [y,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        · simpa [y,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_of_ne hij,
            Pi.single_eq_of_ne hij] using hx i (by simp [hi,hij])
      have he : y + x j • d = x := by
        funext i
        by_cases hij : i = j
        · subst i; simp [y,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        · simp [y,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hij,Function.update_of_ne hij,
            Pi.single_eq_of_ne hij]
      rw [← he, ← eval_restrictionToAffineLine]
      change Q.eval (x j) = 0
      rw [hQ,Polynomial.eval_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hstep Finset.univ x (fun i hi => False.elim (hi (Finset.mem_univ i)))

/-- Multivariate polynomial polarization with the two sets of chart
parameters independent. This formalizes the complete finite polynomial
analogue of polarization (not the convergence argument for analytic
charts used by the manuscript). -/
theorem all_polynomial_conjugate_diagonals_are_determining
    {σ : Type*} [Fintype σ] (P : MvPolynomial (σ × Bool) ℂ)
    (diagonal : ∀ z : σ → ℂ,
      MvPolynomial.eval (fun p => if p.2 then z p.1 else star (z p.1)) P = 0) :
    P = 0 := by
  classical
  let term (j : σ × Bool) : MvPolynomial (σ × Bool) ℂ :=
    MvPolynomial.X (j.1,true) +
      MvPolynomial.C (if j.2 then Complex.I else -Complex.I) * MvPolynomial.X (j.1,false)
  let q := MvPolynomial.eval₂Hom MvPolynomial.C term P
  let assn (z : σ × Bool → ℂ) (j : σ × Bool) :=
    z (j.1,true) + (if j.2 then Complex.I else -Complex.I) * z (j.1,false)
  have eqEval (z : σ × Bool → ℂ) : MvPolynomial.eval z q = MvPolynomial.eval (assn z) P := by
    have he : (MvPolynomial.eval z).comp (MvPolynomial.eval₂Hom MvPolynomial.C term) =
        MvPolynomial.eval (assn z) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [RingHom.comp_apply]
      · intro i; simp [RingHom.comp_apply,term,assn]
    exact RingHom.congr_fun he P
  have hq : q = 0 := by
    apply multivariate_polynomial_zero_of_all_real_evaluations
    intro x
    rw [eqEval]
    let z (i : σ) := (x (i,true):ℂ) + Complex.I*(x (i,false):ℂ)
    have he : assn (fun i => (x i:ℂ)) =
        (fun p : σ × Bool => if p.2 then z p.1 else star (z p.1)) := by
      funext i
      rcases i with ⟨i,j⟩
      cases j <;> simp [assn,z,star_add,star_mul,Complex.star_def,Complex.conj_I,mul_comm]
    rw [he]
    exact diagonal z
  apply MvPolynomial.funext
  intro u
  let v (j : σ × Bool) := if j.2 then
    (u (j.1,true)+u (j.1,false)) / 2
    else (-Complex.I)*((u (j.1,true)-u (j.1,false)) / 2)
  have hv : assn v = u := by
    funext j
    rcases j with ⟨i,b⟩
    have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
    have hnI : -Complex.I * (-Complex.I) = -1 := by simp [Complex.I_mul_I]
    cases b <;> simp only [assn,v,if_true,if_false,Bool.false_eq_true,←mul_assoc,hI,hnI,one_mul] <;> ring
  rw [map_zero, ← hv, ← eqEval, hq, map_zero]

#print axioms multivariate_polynomial_zero_of_all_real_evaluations
#print axioms all_polynomial_conjugate_diagonals_are_determining
end PPTRank
