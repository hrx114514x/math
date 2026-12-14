import Suite.PPTProductKernel
import Mathlib.Data.Complex.BigOperators

open scoped Matrix ComplexOrder BigOperators
namespace PPTActivationSteering

variable {I A B C : Type*} [Fintype A] [Fintype B]

/-- The active indices of a nonzero residual tensor cannot have a
nonzero common annihilator on Alice, by taking a single nonzero Bob slice.
No product assumption on the residual array. -/
theorem contraction_active
    (a : I → A → ℂ) (b : I → B → ℂ)
    (unextendible : ∀ x y, x ≠ 0 → y ≠ 0 →
      ∃ i, dotProduct (star (a i)) x ≠ 0 ∧ dotProduct (star (b i)) y ≠ 0)
    (z : B → C → ℂ) (hz : z ≠ 0) (x : A → ℂ) (hx : x ≠ 0) :
    ∃ i, dotProduct (star (a i)) x ≠ 0 ∧
      (fun c => dotProduct (star (b i)) (fun j => z j c)) ≠ 0 := by
  classical
  have hcol : ∃ c, (fun j => z j c) ≠ 0 := by
    by_contra! h
    apply hz
    funext j c
    exact congrFun (h c) j
  obtain ⟨c,hc⟩ := hcol
  obtain ⟨i,ha,hb⟩ := unextendible x (fun j => z j c) hx hc
  exact ⟨i,ha,fun h => hb (congrFun h c)⟩

/-- Explicit unnormalized Bob operator for an Alice measurement effect. -/
noncomputable def conditional (R : Matrix (A × B) (A × B) ℂ) (E : Matrix A A ℂ) : Matrix B B ℂ :=
  Matrix.of fun j k => ∑ a : A, ∑ b : A, E a b * R (b,j) (a,k)

theorem conditional_hermitian (R : Matrix (A × B) (A × B) ℂ)
    (E : Matrix A A ℂ) (hR : R.IsHermitian) (hE : E.IsHermitian) :
    (conditional R E).IsHermitian := by
  have er (x y : A × B) : star (R y x) = R x y :=
    congr_fun (congr_fun hR x) y
  have ee (x y : A) : star (E y x) = E x y :=
    congr_fun (congr_fun hE x) y
  change (conditional R E)ᴴ = conditional R E
  ext j k
  simp only [Matrix.conjTranspose_apply, conditional, Matrix.of_apply, star_sum,
    star_mul, er, ee]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Conditioning a positive state by a positive local effect gives a
positive Bob operator. The coordinate formula is a sum of compressed
transposes of the effect, not an assumed positivity rule. -/
theorem conditional_positive (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef)
    (E : Matrix A A ℂ) (hE : E.PosSemidef) : (conditional R E).PosSemidef := by
  classical
  obtain ⟨G,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hR
  let C : A × B → Matrix A B ℂ := fun i => Matrix.of fun a b => G i (a,b)
  have hdecomp : conditional (Gᴴ*G) E = ∑ i, (C i)ᴴ * Eᵀ * C i := by
    ext x y
    simp only [conditional, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.sum_apply, C]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2,a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hdecomp]
  suffices hs : ∀ s : Finset (A × B), (∑ i ∈ s, (C i)ᴴ * Eᵀ * C i).PosSemidef by
    exact hs Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hE.transpose.conjTranspose_mul_mul_same (C i)).add ih

/-- When the effect has support in the prescribed kernel, the conditional
operator annihilates the indicated Bob direction exactly. All transposes
and input/output index orders are checked on the actual complex matrices. -/
theorem conditional_kills (R : Matrix (A × B) (A × B) ℂ)
    (Q E : Matrix A A ℂ) (hQ : Q.IsHermitian) (hE : E.IsHermitian)
    (hEQ : E*Q = 0) (v : B → ℂ)
    (hkernel : ∀ x, Q.mulVec x = 0 → R.mulVec (PPTProductKernel.tensor x v) = 0) :
    (conditional R E).mulVec v = 0 := by
  have hQE : Q*E = 0 := by
    have h := congrArg Matrix.conjTranspose hEQ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hQ.eq, hE.eq] using h
  have hk (b : A) : R.mulVec (PPTProductKernel.tensor (fun a => E a b) v) = 0 := by
    apply hkernel
    funext a
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply,
      Matrix.zero_apply] using congr_fun (congr_fun hQE a) b
  funext j
  simp only [conditional, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have hp := congr_fun (hk b) (b,j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, PPTProductKernel.tensor,
    Pi.zero_apply] at hp
  convert hp using 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A direction that overlaps a killed vector cannot belong to the range
of a Hermitian conditional operator. -/
theorem not_in_range_of_overlap_kernel (W : Matrix B B ℂ) (hW : W.IsHermitian)
    (v y : B → ℂ) (hzero : W.mulVec v = 0)
    (hnon : dotProduct (star v) y ≠ 0) :
    y ∉ Set.range W.mulVec := by
  rintro ⟨x,rfl⟩
  apply hnon
  rw [Matrix.dotProduct_mulVec, ← hW.eq, ← Matrix.star_mulVec, hzero, star_zero, zero_dotProduct]

theorem conditional_excludes (R : Matrix (A × B) (A × B) ℂ) (hR : R.IsHermitian)
    (Q E : Matrix A A ℂ) (hQ : Q.IsHermitian) (hE : E.IsHermitian)
    (hEQ : E*Q = 0) (v y : B → ℂ)
    (hkernel : ∀ x, Q.mulVec x = 0 → R.mulVec (PPTProductKernel.tensor x v) = 0)
    (hoverlap : dotProduct (star v) y ≠ 0) :
    y ∉ Set.range (conditional R E).mulVec :=
  not_in_range_of_overlap_kernel _ (conditional_hermitian R E hR hE) v y
    (conditional_kills R Q E hQ hE hEQ v hkernel) hoverlap

#print axioms conditional_positive
#print axioms conditional_excludes
#print axioms contraction_active
#print axioms conditional_kills
#print axioms not_in_range_of_overlap_kernel
end PPTActivationSteering
