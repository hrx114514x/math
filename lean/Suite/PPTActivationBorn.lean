import Suite.PPTActivationFiniteGame

open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators Kronecker
namespace PPTActivationBorn
noncomputable section

open PPTActivationFiniteGame PPTActivationSteering PPTActivationEffects PPTActivationGame
variable {A B X O : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype O]
  [DecidableEq A] [DecidableEq B]

theorem nonneg_weight (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (hU : U.PosSemidef) (hV : V.PosSemidef) :
    0 ≤ weight R U V := by
  rw [weight_eq_conditional]
  obtain ⟨G,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hV
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Gᴴ]
  have h := (conditional_positive R hR U hU).mul_mul_conjTranspose_same G
  unfold Matrix.trace
  refine Finset.sum_nonneg fun j _ => ?_
  have hstar : star (Pi.single j (1:ℂ) : B → ℂ) = Pi.single j (1:ℂ) := by
    funext k
    by_cases hj : k = j
    · subst k
      simp only [Pi.star_apply,Pi.single_eq_same,star_one]
    · simp only [Pi.star_apply,Pi.single_eq_of_ne hj,star_zero]
  simpa only [Matrix.diag_apply,hstar,Matrix.mulVec_single_one,single_one_dotProduct,
    Matrix.transpose_apply] using h.2 (Pi.single j 1)

theorem sum_weight (R : Matrix (A × B) (A × B) ℂ) (hR : R.trace = 1)
    (U : O → Matrix A A ℂ) (V : X → Matrix B B ℂ)
    (hU : POVM U) (hV : POVM V) :
    (∑ a, ∑ v, weight R (U a) (V v)) = 1 := by
  have htotal : (∑ a, ∑ v, U a ⊗ₖ V v) =
      (1 : Matrix (A × B) (A × B) ℂ) := by
    calc
      _ = (∑ a, U a) ⊗ₖ (∑ v, V v) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [Matrix.sum_apply, Matrix.kronecker_apply]
        rw [Finset.sum_mul_sum]
      _ = _ := by rw [hU.2,hV.2,Matrix.one_kronecker_one]
  simp only [weight, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [htotal,one_mul,hR]

/-- End-to-end finite-game correctness when the first-stage geometric
certificate and second-stage norm-amplification certificate are supplied.
The witnesses are genuine matrix POVMs and normalized Born distributions. -/
theorem correctness_of_stage_certificates
    (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef) (htr : R.trace = 1)
    (Q : X → O → Matrix A A ℂ) (hQ : ∀ x i, OrthogonalProjection (Q x i))
    (p : X → O → ℝ) (hp : ∀ x i, 0 ≤ p x i) (hps : ∀ x, (∑ i, p x i) = 1)
    (hsmall : ∀ x, ‖∑ i, (p x i:ℂ) • Q x i‖ < 1/6)
    (htest : ∀ y : B → ℂ, y ≠ 0 → ∃ (x : X) (v : O → B → ℂ), ∀ i,
      dotProduct (star (v i)) y ≠ 0 ∧ ∀ z, (Q x i).mulVec z = 0 →
        R.mulVec (PPTProductKernel.tensor z (v i)) = 0)
    (hamplify : ∀ U : X → O → Matrix A A ℂ, (∀ x, POVM (U x)) →
      (∀ f : X → O, ∀ y : B → ℂ,
        (∀ x, y ∈ Set.range (conditional R (U x (f x))).mulVec) → y = 0) →
      ∃ (P : X → O → Matrix B B ℂ) (w : (X → O) → X → ℝ),
        (∀ x a, OrthogonalProjection (P x a)) ∧
        (∀ x a, P x a * conditional R (U x a) = conditional R (U x a)) ∧
        (∀ f x, 0 ≤ w f x) ∧ (∀ f, (∑ x, w f x) = 1) ∧
        ∀ f, ‖∑ x, (w f x:ℂ) • P x (f x)‖ < 1/6) :
    ∃ (U : X → O → Matrix A A ℂ) (V : (X → O) → X → Matrix B B ℂ),
      (∀ x, POVM (U x)) ∧ (∀ f, POVM (V f)) ∧
      (∀ x f a v, 0 ≤ weight R (U x a) (V f v)) ∧
      (∀ x f, (∑ a, ∑ v, weight R (U x a) (V f v)) = 1) ∧
      (∀ x f a v, Loses x f a v → weight R (U x a) (V f v) = 0) ∧
      (∀ alice : X → O, ∀ bob : (X → O) → X, ∃ x f, Loses x f (alice x) (bob f)) := by
  obtain ⟨U,hU,hsteer⟩ := first_stage_steering R hR Q hQ p hp hps hsmall htest
  obtain ⟨P,w,hP,hsupport,hw,hws,hwsmall⟩ := hamplify U hU hsteer
  obtain ⟨V,hV,hwin,hlose⟩ :=
    second_stage_perfect_game R hR htr U hU P hP hsupport w hw hws hwsmall
  exact ⟨U,V,hU,hV,
    fun x f a v => nonneg_weight R hR _ _ ((hU x).1 a) ((hV f).1 v),
    fun x f => sum_weight R htr _ _ (hU x) (hV f), hwin,hlose⟩

/-- Version allowing different finite dimensions and alphabets after the
state/measurement lift (in the manuscript these are the k-fold products).
The supplied lift must obey actual state, POVM, support and norm certificates. -/
theorem correctness_of_lifted_certificates
    {A' B' X' O' : Type*} [Fintype A'] [Fintype B'] [Fintype X'] [Fintype O']
    [DecidableEq A'] [DecidableEq B']
    (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef)
    (Q : X → O → Matrix A A ℂ) (hQ : ∀ x i, OrthogonalProjection (Q x i))
    (p : X → O → ℝ) (hp : ∀ x i, 0 ≤ p x i) (hps : ∀ x, (∑ i, p x i) = 1)
    (hsmall : ∀ x, ‖∑ i, (p x i:ℂ) • Q x i‖ < 1/6)
    (htest : ∀ y : B → ℂ, y ≠ 0 → ∃ (x : X) (v : O → B → ℂ), ∀ i,
      dotProduct (star (v i)) y ≠ 0 ∧ ∀ z, (Q x i).mulVec z = 0 →
        R.mulVec (PPTProductKernel.tensor z (v i)) = 0)
    (lift : ∀ U : X → O → Matrix A A ℂ, (∀ x, POVM (U x)) →
      (∀ f : X → O, ∀ y : B → ℂ,
        (∀ x, y ∈ Set.range (conditional R (U x (f x))).mulVec) → y = 0) →
      ∃ (R' : Matrix (A' × B') (A' × B') ℂ) (U' : X' → O' → Matrix A' A' ℂ)
        (P : X' → O' → Matrix B' B' ℂ) (w : (X' → O') → X' → ℝ),
        R'.PosSemidef ∧ R'.trace = 1 ∧ (∀ x, POVM (U' x)) ∧
        (∀ x a, OrthogonalProjection (P x a)) ∧
        (∀ x a, P x a * conditional R' (U' x a) = conditional R' (U' x a)) ∧
        (∀ f x, 0 ≤ w f x) ∧ (∀ f, (∑ x, w f x) = 1) ∧
        ∀ f, ‖∑ x, (w f x:ℂ) • P x (f x)‖ < 1/6) :
    ∃ (R' : Matrix (A' × B') (A' × B') ℂ) (U' : X' → O' → Matrix A' A' ℂ)
      (V : (X' → O') → X' → Matrix B' B' ℂ),
      R'.PosSemidef ∧ R'.trace = 1 ∧ (∀ x, POVM (U' x)) ∧ (∀ f, POVM (V f)) ∧
      (∀ x f a v, 0 ≤ weight R' (U' x a) (V f v)) ∧
      (∀ x f, (∑ a, ∑ v, weight R' (U' x a) (V f v)) = 1) ∧
      (∀ x f a v, Loses x f a v → weight R' (U' x a) (V f v) = 0) ∧
      (∀ alice : X' → O', ∀ bob : (X' → O') → X', ∃ x f, Loses x f (alice x) (bob f)) := by
  obtain ⟨U,hU,hsteer⟩ := first_stage_steering R hR Q hQ p hp hps hsmall htest
  obtain ⟨R',U',P,w,hR',htr,hU',hP,hsupport,hw,hws,hwsmall⟩ := lift U hU hsteer
  obtain ⟨V,hV,hwin,hlose⟩ :=
    second_stage_perfect_game R' hR' htr U' hU' P hP hsupport w hw hws hwsmall
  exact ⟨R',U',V,hR',htr,hU',hV,
    fun x f a v => nonneg_weight R' hR' _ _ ((hU' x).1 a) ((hV f).1 v),
    fun x f => sum_weight R' htr _ _ (hU' x) (hV f), hwin,hlose⟩

#print axioms correctness_of_lifted_certificates
#print axioms correctness_of_stage_certificates
end
end PPTActivationBorn
