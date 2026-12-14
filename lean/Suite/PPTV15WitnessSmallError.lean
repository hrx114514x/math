import Suite.PPTV15SeparableWitness

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
local notation "M" => Matrix (A×B) (A×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem anchor_matrix_expectation (α : A→ℂ) (X : M) :
    (((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ))*X).trace =
      form (bobMarginal X) α α := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.kronecker_apply,Matrix.one_apply,
    pairOuter,bobMarginal,Matrix.of_apply,LeanSuite.GlueV10.form,Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.mul_sum]
  have e (a : A) (y : B) (b : A) :
      (∑ y' : B, α a*star (α b)*(if y=y' then 1 else 0)*X (b,y') (a,y)) =
      α a*star (α b)*X (b,y) (a,y) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy; simp [Ne.symm hy]
    · simp
  simp_rw [e]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ a : A, ∑ b : A, ∑ y : B, α a*star (α b)*X (b,y) (a,y) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ b : A, ∑ a : A, ∑ y : B, α a*star (α b)*X (b,y) (a,y) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- The checked witness detects entanglement of a normalized matrix
whose actual paired subspace expectations are uniformly O(t^L).
This immediately applies to the canonical induction's small-error
endpoints once their factor chain and label data are assembled. -/
theorem nonseparable_for_small_pair_error
    (P : I→Matrix A A ℂ) (Q : I→Matrix B B ℂ) (α : A→ℂ) (c : ℝ) (cp : 0<c)
    (hp : ∀ a : A→ℂ, ∀ b : B→ℂ,
      c*(form ((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ)) (prodVec a b) (prodVec a b)).re ≤
        ∑ i,(form (P i ⊗ₖ Q i) (prodVec a b) (prodVec a b)).re)
    (X : ℝ→M) (ε H : ℝ) (hH : 0≤H) (hε : 0<ε) (L : ℕ) (hL : 1≤L)
    (hα : ∀ t, 0<t → t≤ε → form (bobMarginal (X t)) α α=1)
    (he : ∀ t, 0<t → t≤ε → ∀ i, (((P i) ⊗ₖ (Q i))*X t).trace.re≤H*t^L) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t, 0<t → t≤δ → ¬productSeparable (X t) := by
  let K := (Fintype.card I:ℝ)*H
  have K0 : 0≤K := mul_nonneg (by positivity) hH
  have dn : 0<K+1 := by linarith
  refine ⟨min ε (min 1 (c/(2*(K+1)))),lt_min hε (lt_min (by norm_num) (by positivity)),
    fun t ht htd sep => ?_⟩
  have hte := htd.trans (min_le_left _ _)
  have htm := htd.trans (min_le_right _ _)
  have ht1 := htm.trans (min_le_left _ _)
  have htC := htm.trans (min_le_right _ _)
  have hh := matrix_separable_witness_from_product P Q α c hp (X t) sep
  rw [anchor_matrix_expectation,hα t ht hte,Complex.one_re,mul_one] at hh
  have hz := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => he t ht hte i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  have eb : c≤K*t^L := by
    have h := hh.trans hz
    calc
      c ≤ (Fintype.card I:ℝ)*(H*t^L) := h
      _ = _ := by dsimp [K]; ring
  have ee : t^L≤t := by simpa using pow_le_pow_of_le_one ht.le ht1 hL
  have hc : K*t≤c/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp htC
    nlinarith
  have f := eb.trans ((mul_le_mul_of_nonneg_left ee K0).trans hc)
  linarith

#print axioms nonseparable_for_small_pair_error
end
end LeanSuite.PPTSlot
