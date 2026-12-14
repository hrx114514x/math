import Suite.GlueV10Matched

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
variable {A₁ A₂ B₁ B₂ : Type}
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "S₀" => Submodule ℂ (I → ℂ)

noncomputable def commonProjector : M₀ := fun x y => pVec x * pVec y
local notation "P₀" => commonProjector

@[simp] theorem cp_at_origin : (P₀ : M₀) p p = 1 := by simp [commonProjector]
@[simp] theorem cp_off_row (x y : I) (hx : x ≠ p) : (P₀ : M₀) x y = 0 := by
  simp [commonProjector,hx]
@[simp] theorem cp_off_col (x y : I) (hy : y ≠ p) : (P₀ : M₀) x y = 0 := by
  simp [commonProjector,hy]

theorem cp_herm : (P₀ : M₀).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hx : x = p
  · subst x
    by_cases hy : y = p <;> simp [hy]
  · simp [hx]

@[simp] theorem aft_cp : aft (P₀ : M₀) = P₀ := by
  ext x y
  change pVec (y.1,x.2) * pVec (x.1,y.2) = pVec x * pVec y
  unfold pVec prodv
  ring

theorem aft_add (X Y : M₀) : aft (X+Y) = aft X+aft Y := rfl
theorem aft_sub (X Y : M₀) : aft (X-Y) = aft X-aft Y := rfl
theorem aft_smul (c : ℂ) (X : M₀) : aft (c • X) = c • aft X := rfl
theorem aft_zero : aft (0 : M₀) = 0 := rfl

def matRect (i : Bool) (X : M₀) : Prop :=
  ∀ x y, ¬ rect i x ∨ ¬ rect i y → X x y = 0

theorem rect_origin (i : Bool) : rect i (p : I) := ⟨Or.inl rfl,Or.inl rfl⟩

theorem cp_rect (i : Bool) : matRect i (P₀ : M₀) := by
  intro x y h
  rcases h with h|h
  · exact cp_off_row _ _ fun e => h (e ▸ rect_origin i)
  · exact cp_off_col _ _ fun e => h (e ▸ rect_origin i)

theorem aft_rect {i : Bool} {X : M₀} (h : matRect i X) : matRect i (aft X) := by
  intro x y hxy
  refine h (y.1,x.2) (x.1,y.2) ?_
  unfold rect at hxy ⊢
  tauto

theorem sub_rect {i : Bool} {X Y : M₀} (h : matRect i X) (k : matRect i Y) :
    matRect i (X-Y) := by
  intro x y xy
  change X x y - Y x y = 0
  simp [h x y xy,k x y xy]

theorem matRect_of_supported_cols {i : Bool} {X : M₀} {U : S₀}
    (hX : X.IsHermitian) (hU : supported i U) (hcol : ∀ j, column X j ∈ U) :
    matRect i X := by
  intro x y h
  rcases h with h|h
  · exact hU _ (hcol y) _ h
  · have hh : star (X y x) = X x y := congrFun (congrFun hX x) y
    rw [← hh]
    exact star_eq_zero.mpr (hU _ (hcol x) _ h)

theorem shared_line_only {X : M₀} (h₁ : matRect false X) (h₂ : matRect true X) :
    X = (X p p) • P₀ := by
  classical
  have offrow (x y : I) (hx : x ≠ p) : X x y = 0 := by
    by_cases hr : rect false x
    · exact h₂ _ _ (Or.inl fun hs => hx (rect_inter _ hr hs))
    · exact h₁ _ _ (Or.inl hr)
  have offcol (x y : I) (hy : y ≠ p) : X x y = 0 := by
    by_cases hr : rect false y
    · exact h₂ _ _ (Or.inr fun hs => hy (rect_inter _ hr hs))
    · exact h₁ _ _ (Or.inr hr)
  ext x y
  by_cases hx : x = p
  · subst x
    by_cases hy : y = p
    · subst y
      simp [Matrix.smul_apply,smul_eq_mul]
    · simp [offcol _ _ hy,Matrix.smul_apply,smul_eq_mul,hy]
  · simp [offrow _ _ hx,Matrix.smul_apply,smul_eq_mul,hx]

theorem no_shared_product {X Y : S₀} (h : noMatched X Y) (hx : pVec ∈ X) :
    pVec ∉ Y := by
  intro hy
  have u : (fun k : Part A₁ A₂ => star (unitAtNone k)) = unitAtNone := by ext k; simp
  have e := h unitAtNone unitAtNone hx (by rwa [u])
  have eq : (pVec : I → ℂ) = 0 := e
  have tt := congrFun eq p
  simpa using tt

#print axioms shared_line_only
end LeanSuite.GlueV10
