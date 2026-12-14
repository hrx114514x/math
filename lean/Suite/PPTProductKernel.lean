import Suite.PPTCover
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

open scoped Matrix ComplexOrder BigOperators
namespace PPTProductKernel
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J]

def tensor (a : I → ℂ) (b : J → ℂ) : I × J → ℂ :=
  fun i => a i.1*b i.2

private def projector {B : Type*} (w : B → ℂ) : Matrix B B ℂ :=
  Matrix.of fun i j => w i * star (w j)

private def expectation {B : Type*} [Fintype B] (z : B → ℂ) (M : Matrix B B ℂ) : ℂ :=
  dotProduct (star z) (M.mulVec z)

private theorem expectation_projector {B : Type*} [Fintype B] (z w : B → ℂ) :
    expectation z (projector w) =
    star (dotProduct (star w) z) * dotProduct (star w) z := by
  have h (i : B) : (projector w).mulVec z i = w i * dotProduct (star w) z := by
    simp only [projector, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ i, star (z i) * ((projector w).mulVec z i)) = _
  simp_rw [h, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem expectation_sum {B : Type*} [Fintype B] {r : ℕ}
    (z : B → ℂ) (M : Fin r → Matrix B B ℂ) :
    expectation z (∑ i, M i) = ∑ i, expectation z (M i) := by
  classical
  suffices h : ∀ s : Finset (Fin r), expectation z (∑ i ∈ s, M i) =
      ∑ i ∈ s, expectation z (M i) by exact h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [expectation]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, expectation, Matrix.add_mulVec, dotProduct_add] at *
    rw [ih]

/-- Separability as a finite sum of positive pure product projectors.
Nonnegative scalar coefficients can be absorbed into the factors. -/
def Sep (M : Matrix (I × J) (I × J) ℂ) : Prop :=
  ∃ (r : ℕ) (a : Fin r → I → ℂ) (b : Fin r → J → ℂ),
    M = ∑ i, projector (tensor (a i) (b i))

theorem product_dot (u a : I → ℂ) (v b : J → ℂ) :
    dotProduct (star (tensor u v)) (tensor a b) =
      dotProduct (star u) a * dotProduct (star v) b := by
  simp only [dotProduct, Pi.star_apply, tensor, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Nonzero matrices with unextendible product kernel directions are not
separable. The matrix need not be assumed Hermitian for this implication. -/
theorem not_sep_of_product_kernel (M : Matrix (I × J) (I × J) ℂ)
    (hM : M ≠ 0) (u : K → I → ℂ) (v : K → J → ℂ)
    (hz : ∀ k, M.mulVec (tensor (u k) (v k)) = 0)
    (hu : ∀ (a : I → ℂ) (b : J → ℂ),
      (∀ k, dotProduct (star (tensor (u k) (v k))) (tensor a b) = 0) →
      a = 0 ∨ b = 0) : ¬ Sep M := by
  rintro ⟨r,a,b,h⟩
  have vanish (k : K) (i : Fin r) :
      dotProduct (star (tensor (u k) (v k))) (tensor (a i) (b i)) = 0 := by
    let z := tensor (u k) (v k)
    have h0 : expectation z M = 0 := by
      unfold expectation z
      rw [hz, dotProduct_zero]
    rw [h, expectation_sum] at h0
    simp_rw [expectation_projector] at h0
    have hs := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.zero_re] at hs
    have he (i : Fin r) :
        (star (dotProduct (star (tensor (a i) (b i))) z) *
         dotProduct (star (tensor (a i) (b i))) z).re =
        Complex.normSq (dotProduct (star (tensor (a i) (b i))) z) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp only [Complex.ofReal_re]
    simp_rw [he] at hs
    have hi : Complex.normSq (dotProduct (star (tensor (a i) (b i))) z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
        hs i (Finset.mem_univ _)
    have hr := congrArg star (Complex.normSq_eq_zero.mp hi)
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, star_zero] at hr
    simpa only [dotProduct, z, mul_comm] using hr
  apply hM
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  rcases hu (a i) (b i) (fun k => vanish k i) with ha | hb
  · ext j k; simp [ha, projector, tensor]
  · ext j k; simp [hb, projector, tensor]

/-- An abstract criterion with the exact size threshold for the
15-direction proof in dimensions 6 and 10. -/
theorem not_sep_of_two_sided_span [Fintype K] (L R : ℕ)
    (M : Matrix (I × J) (I × J) ℂ) (hM : M ≠ 0)
    (u : K → I → ℂ) (v : K → J → ℂ)
    (hcard : L+R ≤ Fintype.card K+1)
    (hL : ∀ (a : I → ℂ) (S : Finset K), L ≤ S.card →
      (∀ k ∈ S, dotProduct (star (u k)) a = 0) → a = 0)
    (hR : ∀ (b : J → ℂ) (S : Finset K), R ≤ S.card →
      (∀ k ∈ S, dotProduct (star (v k)) b = 0) → b = 0)
    (hz : ∀ k, M.mulVec (tensor (u k) (v k)) = 0) : ¬ Sep M := by
  apply not_sep_of_product_kernel M hM u v hz
  intro a b hh
  refine PPTCover.two_sides hcard (fun k x => dotProduct (star (u k)) x)
    (fun k y => dotProduct (star (v k)) y) a b (hL a) (hR b) ?_
  intro k
  simpa only [product_dot] using hh k

#print axioms not_sep_of_two_sided_span

end
end PPTProductKernel
