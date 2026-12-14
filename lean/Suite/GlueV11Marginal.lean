import Suite.GlueV10Theorem

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false

section generic
variable {A B : Type} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

noncomputable def marginalL (X : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, X (a,b) (a',b)
noncomputable def marginalR (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, X (a,b) (a,b')

theorem marginalL_add (X Y : Matrix (A × B) (A × B) ℂ) :
    marginalL (X+Y) = marginalL X+marginalL Y := by
  ext a a'
  simp only [marginalL,Matrix.add_apply,Finset.sum_add_distrib]

theorem marginalR_add (X Y : Matrix (A × B) (A × B) ℂ) :
    marginalR (X+Y) = marginalR X+marginalR Y := by
  ext b b'
  simp only [marginalR,Matrix.add_apply,Finset.sum_add_distrib]

private theorem marginalL_formula (X : Matrix (A × B) (A × B) ℂ) :
    marginalL X = ∑ b : B, X.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
  ext a a'; simp [marginalL,Matrix.sum_apply]

private theorem marginalR_formula (X : Matrix (A × B) (A × B) ℂ) :
    marginalR X = ∑ a : A, X.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
  ext b b'; simp [marginalR,Matrix.sum_apply]

theorem marginalL_psd {X : Matrix (A × B) (A × B) ℂ} (h : X.PosSemidef) :
    (marginalL X).PosSemidef := by
  rw [marginalL_formula]
  classical
  suffices hh : ∀ s : Finset B, (∑ b ∈ s, X.submatrix (fun a => (a,b)) (fun a => (a,b))).PosSemidef from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (h.submatrix (fun a => (a,b))).add ih

theorem marginalR_psd {X : Matrix (A × B) (A × B) ℂ} (h : X.PosSemidef) :
    (marginalR X).PosSemidef := by
  rw [marginalR_formula]
  classical
  suffices hh : ∀ s : Finset A, (∑ a ∈ s, X.submatrix (fun b => (a,b)) (fun b => (a,b))).PosSemidef from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.submatrix (fun b => (a,b))).add ih

theorem psd_kernel_left {U V : Matrix A A ℂ} (hA : U.PosSemidef) (hB : V.PosSemidef)
    (v : _ → ℂ) (h : (U+V)*ᵥv=0) : U*ᵥv=0 := by
  have hadd : star v ⬝ᵥ (U *ᵥ v) + star v ⬝ᵥ (V *ᵥ v) = 0 := by
    rw [← dotProduct_add,← Matrix.add_mulVec,h,dotProduct_zero]
  have hp : star v ⬝ᵥ (U *ᵥ v) = 0 := by
    apply le_antisymm _ (hA.2 v)
    rw [← hadd]
    exact le_add_of_nonneg_right (hB.2 v)
  exact (hA.dotProduct_mulVec_zero_iff v).mp hp

theorem psd_kernel_right {U V : Matrix A A ℂ} (hA : U.PosSemidef) (hB : V.PosSemidef)
    (v : _ → ℂ) (h : (U+V)*ᵥv=0) : V*ᵥv=0 :=
  psd_kernel_left hB hA v (by rwa [add_comm])

theorem psd_posDef_of_no_kernel {T : Matrix A A ℂ} (hT : T.PosSemidef)
    (h : ∀ v : A → ℂ, T *ᵥ v = 0 → v = 0) : T.PosDef := by
  refine ⟨hT.isHermitian,?_⟩
  intro v hv
  apply lt_of_le_of_ne (hT.2 v)
  exact fun he => hv (h v ((hT.dotProduct_mulVec_zero_iff v).mp he.symm))

theorem transpose_kernel_iff {T : Matrix A A ℂ} (hT : T.IsHermitian) (v : A → ℂ) :
    Tᵀ *ᵥ (star v) = 0 ↔ T *ᵥ v = 0 := by
  have e : Tᵀ *ᵥ (star v) = star (T *ᵥ v) := by
    ext i
    change (∑ j, T j i * star (v j)) = star (∑ j, T i j * v j)
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh : star (T i j) = T j i := congrFun (congrFun hT j) i
    rw [star_mul',hh]
  rw [e,star_eq_zero]

end generic

section rectangles
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "A" => Part A₁ A₂
local notation "B" => Part B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂

@[simp] theorem marginalL_aft (X : M₀) : marginalL (aft X) = (marginalL X)ᵀ := rfl
@[simp] theorem marginalR_aft (X : M₀) : marginalR (aft X) = marginalR X := rfl

def allowed (i : Bool) (a : Part A₁ A₂) : Prop := a = none ∨ side a = some i

theorem allowed_cover (x : Part A₁ A₂) : allowed false x ∨ allowed true x := by
  rcases x with _|(_|_) <;> simp [allowed,side]

/-- Full local rank on the embedded rectangle means that a marginal
has no kernel on the rectangle's own coordinate support. -/
def fullLocal (X : M₀) (i : Bool) : Prop :=
  (∀ v : A → ℂ, marginalL X *ᵥ v = 0 → ∀ a, allowed i a → v a = 0) ∧
  (∀ v : B → ℂ, marginalR X *ᵥ v = 0 → ∀ b, allowed i b → v b = 0)

theorem fullLocal_aft {X : M₀} {i : Bool} (hx : X.PosSemidef) (h : fullLocal X i) :
    fullLocal (aft X) i := by
  constructor
  · intro v hv a ha
    have he : marginalL X *ᵥ star v = 0 := by
      apply (transpose_kernel_iff (marginalL_psd hx).isHermitian (star v)).mp
      simpa [marginalL_aft] using hv
    have he' : star (v a) = 0 := h.1 _ he a ha
    exact star_eq_zero.mp he'
  · intro v hv b hb
    rw [marginalR_aft] at hv
    exact h.2 _ hv b hb

/-- For two normalized seeds, fullness on their private rectangles forces
both global marginals to be positive definite, not just nonzero. -/
theorem glued_marginals_posDef {X₁ X₂ : M₀}
    (H₁ : NormalizedSeed false X₁) (H₂ : NormalizedSeed true X₂)
    (L₁ : fullLocal X₁ false) (L₂ : fullLocal X₂ true) :
    (marginalL (glue X₁ X₂)).PosDef ∧ (marginalR (glue X₁ X₂)).PosDef := by
  let R := glue X₁ X₂
  have hR : R.PosSemidef := by
    change (glue X₁ X₂).PosSemidef
    rw [glue_repr]
    exact H₁.subtract_psd.add H₂.ppt_other
  have HL₁ := fullLocal_aft H₁.psd L₁
  have HL₂ := fullLocal_aft H₂.psd L₂
  constructor
  · apply psd_posDef_of_no_kernel (marginalL_psd hR)
    intro v hv
    have ht : marginalL (aft R) *ᵥ star v = 0 := by
      rw [marginalL_aft]
      exact (transpose_kernel_iff (marginalL_psd hR).isHermitian _).mpr hv
    have e1 := ht
    have e2 := hv
    change marginalL (aft (glue X₁ X₂)) *ᵥ star v = 0 at e1
    change marginalL (glue X₁ X₂) *ᵥ v = 0 at e2
    rw [glue_repr_pt,marginalL_add] at e1
    rw [glue_repr,marginalL_add] at e2
    have h1 := psd_kernel_left (marginalL_psd H₁.ppt_other)
      (marginalL_psd H₂.subtract_psd) _ e1
    have h2 := psd_kernel_right (marginalL_psd H₁.subtract_psd)
      (marginalL_psd H₂.ppt_other) _ e2
    funext a
    rcases allowed_cover a with hf|ht'
    · exact star_eq_zero.mp (HL₁.1 _ h1 _ hf)
    · exact HL₂.1 _ h2 _ ht'
  · apply psd_posDef_of_no_kernel (marginalR_psd hR)
    intro v hv
    have e1 : marginalR (aft R) *ᵥ v = 0 := by simpa using hv
    have e2 := hv
    change marginalR (aft (glue X₁ X₂)) *ᵥ v = 0 at e1
    change marginalR (glue X₁ X₂) *ᵥ v = 0 at e2
    rw [glue_repr_pt,marginalR_add] at e1
    rw [glue_repr,marginalR_add] at e2
    have h1 := psd_kernel_left (marginalR_psd H₁.ppt_other)
      (marginalR_psd H₂.subtract_psd) _ e1
    have h2 := psd_kernel_right (marginalR_psd H₁.subtract_psd)
      (marginalR_psd H₂.ppt_other) _ e2
    funext b
    exact (allowed_cover b).elim (fun f => HL₁.2 _ h1 _ f) (fun t => HL₂.2 _ h2 _ t)

/-- Actual global local ranks, in the manuscript's exact form. -/
theorem full_local_ranks_glued {X₁ X₂ : M₀}
    (H₁ : NormalizedSeed false X₁) (H₂ : NormalizedSeed true X₂)
    (L₁ : fullLocal X₁ false) (L₂ : fullLocal X₂ true) :
    (marginalL (glue X₁ X₂)).rank = Fintype.card A₁ + Fintype.card A₂ + 1 ∧
    (marginalR (glue X₁ X₂)).rank = Fintype.card B₁ + Fintype.card B₂ + 1 := by
  obtain ⟨hl,hr⟩ := glued_marginals_posDef H₁ H₂ L₁ L₂
  refine ⟨?_,?_⟩
  · simpa [Fintype.card_option,Fintype.card_sum] using Matrix.rank_of_isUnit _ hl.isUnit
  · simpa [Fintype.card_option,Fintype.card_sum] using Matrix.rank_of_isUnit _ hr.isUnit

#print axioms full_local_ranks_glued
end rectangles
end LeanSuite.GlueV10
