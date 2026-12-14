import Suite.RankFugledeMatrix
import Mathlib.Algebra.Polynomial.Roots

open scoped Matrix BigOperators Polynomial
namespace PPTRank
open Matrix Polynomial
set_option maxHeartbeats 1800000

/-- For finitely many real functions polynomial on every affine real line,
individual nonzero witnesses give a single simultaneous witness.  The proof
avoids the zeros of a product of univariate polynomials on a single line. -/
theorem exists_all_nonzero_of_line_polynomials {H ι : Type*} [AddCommGroup H]
    [Module ℝ H] (f : ι → H → ℝ)
    (line : ∀ k x y, ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = f k (x + t • (y - x)))
    (hit : ∀ k, ∃ x, f k x ≠ 0) (S : Finset ι) :
    ∃ x, ∀ k ∈ S, f k x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hit j
    choose P hP using (fun k => line k x y)
    have h0 (k : ι) : (P k).eval 0 = f k x := by simpa using hP k 0
    have h1 (k : ι) : (P k).eval 1 = f k y := by simpa using hP k 1
    have hne (k : ι) (hk : k ∈ insert j S) : P k ≠ 0 := by
      intro hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hy (by simpa [hp] using (h1 k).symm)
      · exact hx k hk (by simpa [hp] using (h0 k).symm)
    let Q : ℝ[X] := ∏ k ∈ insert j S, P k
    have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
    obtain ⟨t,ht⟩ : ∃ t : ℝ, Q.eval t ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hQ
      apply Polynomial.zero_of_eval_zero
      intro t
      exact not_ne_iff.mp (fun ht => hall ⟨t,ht⟩)
    refine ⟨x + t • (y - x), fun k hk hf => ht ?_⟩
    have hh : (P k).eval t = 0 := (hP k t).trans hf
    change (Polynomial.evalRingHom t) Q = 0
    rw [show Q = ∏ k ∈ insert j S, P k by rfl, map_prod]
    exact Finset.prod_eq_zero hk hh

/-- The exact quadratic expansion of the self-commutator on a real line. -/
theorem self_commutator_real_line {n : Type*} [Fintype n] (A B : Matrix n n ℂ)
    (t : ℝ) :
    (A + (t : ℂ) • B)ᴴ * (A + (t : ℂ) • B) -
       (A + (t : ℂ) • B) * (A + (t : ℂ) • B)ᴴ =
    (Aᴴ*A - A*Aᴴ) + (t : ℂ) • (Aᴴ*B + Bᴴ*A - (A*Bᴴ + B*Aᴴ)) +
       ((t : ℂ)^2) • (Bᴴ*B - B*Bᴴ) := by
  have ht : star (t : ℂ) = (t : ℂ) := by simp
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ht, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, pow_two]
  abel

/-- Each external block is a complex-linear matrix family. If none of the
finitely many blocks is identically normal, their nonnormal witnesses can
be taken at one actual common parameter (no independence between witnesses
and no simultaneous realization assumed). -/
theorem exists_simultaneously_nonnormal {H ι : Type*} [AddCommGroup H] [Module ℂ H]
    [Fintype ι] (n : ι → Type*) [∀ i, Fintype (n i)]
    (M : ∀ i, H →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (hit : ∀ i, ∃ h, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ) :
    ∃ h, ∀ i, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ := by
  classical
  letI : Module ℝ H := Module.compHom H (algebraMap ℝ ℂ)
  let Δ (i : ι) (h : H) := (M i h)ᴴ * M i h - M i h * (M i h)ᴴ
  have hex (i : ι) : ∃ (p q : n i) (proj : ℂ →ₗ[ℝ] ℝ) (h : H), proj (Δ i h p q) ≠ 0 := by
    obtain ⟨h,hh⟩ := hit i
    have hΔ : Δ i h ≠ 0 := sub_ne_zero.mpr hh
    obtain ⟨p,q,hpq⟩ : ∃ p q, Δ i h p q ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hΔ
      ext p q
      exact not_ne_iff.mp (fun hpq => hall ⟨p,q,hpq⟩)
    by_cases hr : (Δ i h p q).re = 0
    · refine ⟨p,q,Complex.imLm,h,?_⟩
      change (Δ i h p q).im ≠ 0
      intro hi
      exact hpq (Complex.ext (by simpa using hr) (by simpa using hi))
    · exact ⟨p,q,Complex.reLm,h,hr⟩
  choose p q proj w hw using hex
  let f (i : ι) (h : H) := proj i (Δ i h (p i) (q i))
  have hline : ∀ i x y, ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = f i (x + t • (y-x)) := by
    intro i x y
    let A := M i x
    let B := M i (y - x)
    let E := Aᴴ * B + Bᴴ * A - (A*Bᴴ + B*Aᴴ)
    refine ⟨C (f i x) + X * C (proj i (E (p i) (q i))) + X^2 * C (f i (y-x)), ?_⟩
    intro t
    have hM : M i (x + t • (y - x)) = A + (t : ℂ) • B := by
      rw [show t • (y - x) = (t : ℂ) • (y - x) by rfl, map_add, map_smul]
    have hcast (z : ℂ) : ((t : ℂ)^2) • z = (t^2 : ℝ) • z := by
      simp [Complex.real_smul]
    have hcast1 (z : ℂ) : (t : ℂ) • z = t • z := by
      simp [Complex.real_smul]
    dsimp only [f, Δ]
    rw [hM, self_commutator_real_line]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, Matrix.add_apply, Matrix.smul_apply,
      hcast, hcast1, map_add, map_smul, smul_eq_mul]
    rfl
  obtain ⟨h,hh⟩ := exists_all_nonzero_of_line_polynomials f hline
    (fun i => ⟨w i,hw i⟩) Finset.univ
  refine ⟨h, fun i he => hh i (Finset.mem_univ i) ?_⟩
  dsimp only [f, Δ]
  simp [he]

#print axioms exists_all_nonzero_of_line_polynomials
#print axioms self_commutator_real_line
#print axioms exists_simultaneously_nonnormal
end PPTRank
