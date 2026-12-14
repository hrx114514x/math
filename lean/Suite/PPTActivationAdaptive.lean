import Suite.PPTActivationEffects
import Mathlib.Data.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker ComplexOrder
namespace PPTActivationAdaptive

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

private theorem kron_positive (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (X ⊗ₖ Y).PosSemidef := by
  classical
  obtain ⟨U,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hX
  obtain ⟨V,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hY
  rw [Matrix.mul_kronecker_mul]
  have hstar : (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.kroneckerMap, star_mul, mul_comm]
  rw [← hstar]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem sum_positive (M : I → Matrix A A ℂ)
    (h : ∀ i, (M i).PosSemidef) : (∑ i, M i).PosSemidef := by
  classical
  suffices hs : ∀ s : Finset I, (∑ i ∈ s, M i).PosSemidef by exact hs Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

section
variable [DecidableEq A] [DecidableEq B]

/-- Backward conditioning for one level of an arbitrary tensor decision tree.
The tail positive matrices W can differ at every child, so this does not
assume independent index choices. -/
theorem backward_condition
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (a c : ℝ) (hc : 0 ≤ c)
    (Q : I → Matrix A A ℂ) (W : I → Matrix B B ℂ)
    (hQ : ∀ i, (Q i).PosSemidef)
    (hbase : ((a:ℂ) • (1 : Matrix A A ℂ) - ∑ i, (p i:ℂ) • Q i).PosSemidef)
    (htail : ∀ i, ((c:ℂ) • (1 : Matrix B B ℂ) - W i).PosSemidef) :
    (((a*c:ℝ):ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
      ∑ i, (p i:ℂ) • (Q i ⊗ₖ W i)).PosSemidef := by
  let idB := (1 : Matrix B B ℂ)
  let D₁ := ((a:ℂ) • (1 : Matrix A A ℂ) - ∑ i, (p i:ℂ) • Q i)
  let D₂ := fun i => (c:ℂ) • idB - W i
  have hsum : (∑ i, (p i:ℂ) • (Q i ⊗ₖ D₂ i)).PosSemidef :=
    sum_positive _ (fun i => PPTActivationEffects.nonneg_smul
      (kron_positive (Q i) (D₂ i) (hQ i) (htail i)) (hp i))
  have hfirst : ((c:ℂ) • (D₁ ⊗ₖ idB)).PosSemidef :=
    PPTActivationEffects.nonneg_smul (kron_positive _ _ hbase Matrix.PosSemidef.one) hc
  have hexact :
      ((c:ℂ) • (D₁ ⊗ₖ idB)) + (∑ i, (p i:ℂ) • (Q i ⊗ₖ D₂ i)) =
      (((a*c:ℝ):ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
        ∑ i, (p i:ℂ) • (Q i ⊗ₖ W i)) := by
    rw [← Matrix.one_kronecker_one (m:=A) (n:=B)]
    ext ⟨x,u⟩ ⟨y,v⟩
    simp only [D₁,D₂,idB, Matrix.kroneckerMap, Matrix.of_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_mul]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hs :
        (∑ i : I, (p i:ℂ) * Q i x y * (1 : Matrix B B ℂ) u v * (c:ℂ)) =
        ∑ i : I, (p i:ℂ) * (Q i x y * ((c:ℂ) * (1 : Matrix B B ℂ) u v)) := by
      apply Finset.sum_congr rfl; intro i _; ring
    apply Eq.symm
    calc
      _ = ((c:ℂ) * (((a:ℂ) * (1 : Matrix A A ℂ) x y) *
          (1 : Matrix B B ℂ) u v)) - ∑ i, (p i:ℂ) * (Q i x y * W i u v) := by ring
      _ = _ := by
        simp only [mul_sub, Finset.mul_sum]
        have hh :
           (∑ i : I, (c:ℂ) * ((p i:ℂ) * Q i x y * (1 : Matrix B B ℂ) u v)) =
           (∑ i : I, (p i:ℂ) * (Q i x y * ((c:ℂ) * (1 : Matrix B B ℂ) u v))) := by
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hh]
        ring
  rw [← hexact]
  exact hfirst.add hsum
end

universe w
/-- Each node retains its own distribution and one subtree per outcome. -/
inductive Tree (I : Type w) : ℕ → Type w
  | leaf : Tree I 0
  | node {n : ℕ} (weights : I → ℝ) (children : I → Tree I n) : Tree I (n+1)

section TreeIteration
variable [DecidableEq A]

noncomputable def Tree.value (Q : I → Matrix A A ℂ) :
    {n : ℕ} → Tree I n → Matrix (Fin n → A) (Fin n → A) ℂ
  | 0, .leaf => 1
  | n+1, .node p child =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
    (∑ i, (p i:ℂ) • (Q i ⊗ₖ (child i).value Q)).submatrix e e

def Tree.admissible (Q : I → Matrix A A ℂ) (a : ℝ) : {n : ℕ} → Tree I n → Prop
  | 0, .leaf => True
  | _+1, .node p child =>
    (∀ i, 0 ≤ p i) ∧
    ((a:ℂ) • (1 : Matrix A A ℂ) - ∑ i, (p i:ℂ) • Q i).PosSemidef ∧
    (∀ i, (child i).admissible Q a)

/-- Actual complex matrix inequality for the manuscript's first-stage
adaptive contraction tree. In particular, each child may have different
probabilities depending on the entire preceding history. -/
theorem adaptive_tensor_upper (Q : I → Matrix A A ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hQ : ∀ i, PPTActivationEffects.OrthogonalProjection (Q i))
    {n : ℕ} (t : Tree I n) (ht : t.admissible Q a) :
    (((a^n:ℝ):ℂ) • (1 : Matrix (Fin n → A) (Fin n → A) ℂ) -
      t.value Q).PosSemidef := by
  classical
  have hp (i : I) : (Q i).PosSemidef := by
    simpa only [(hQ i).1.eq,(hQ i).2] using Matrix.posSemidef_conjTranspose_mul_self (Q i)
  induction t with
  | leaf =>
    simp only [Tree.value, pow_zero, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  | @node n p child ih =>
    have hh := backward_condition p ht.1 a (a^n) (pow_nonneg ha n)
      Q (fun i => (child i).value Q) hp ht.2.1 (fun i => ih i (ht.2.2 i))
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
    let U : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ :=
      ∑ i, (p i:ℂ) • (Q i ⊗ₖ (child i).value Q)
    let c : ℂ := ((a*a^n : ℝ) : ℂ)
    have reindex (Z : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ) :
        (c • (1 : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ) - Z).submatrix e e =
        c • ((1 : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ).submatrix e e) -
          Z.submatrix e e := rfl
    have idReindex :
        (1 : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ).submatrix e e = 1 :=
      Matrix.submatrix_one e e.injective
    have hreorder : ((c • (1 : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ) - U).submatrix e e).PosSemidef :=
      hh.submatrix e
    rw [reindex, idReindex] at hreorder
    simpa only [Tree.value, pow_succ', c, U, e] using hreorder

end TreeIteration
#print axioms backward_condition
#print axioms adaptive_tensor_upper
end PPTActivationAdaptive
