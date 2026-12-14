import Suite.GlueV10Split
import Suite.GlueV10Support

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "S₀" => Submodule ℂ (I → ℂ)
local notation "P₀" => commonProjector

def rigid (X : M₀) : Prop :=
  ∀ Z : M₀, Z.IsHermitian →
    (∀ j, column Z j ∈ ran X) →
    (∀ j, column (aft Z) j ∈ ran (aft X)) →
    ∃ c : ℂ, star c = c ∧ Z = c • X

/-- Coordinate-normalized input to the original gluing operation. Each seed
has already been moved to its coordinate rectangle, and normalized so
subtracting the common projector is positive but removes the common line. -/
structure NormalizedSeed (i : Bool) (X : M₀) : Prop where
  rect_support : matRect i X
  ppt_other : (aft X).PosSemidef
  subtract_psd : (X-P₀).PosSemidef
  subtract_no_line : pVec ∉ ran (X-P₀)
  matched : noMatched (ran X) (ran (aft X))
  rigid_seed : rigid X

theorem NormalizedSeed.psd {X : M₀} {i : Bool} (h : NormalizedSeed i X) :
    X.PosSemidef := by simpa using h.subtract_psd.add (cp_psd : (P₀ : M₀).PosSemidef)

theorem NormalizedSeed.range_sub_le {X : M₀} {i : Bool} (h : NormalizedSeed i X) :
    ran (X-P₀) ≤ ran X := by simpa using psd_add_support_left h.subtract_psd cp_psd

theorem NormalizedSeed.range_has_line {X : M₀} {i : Bool} (h : NormalizedSeed i X) :
    pVec ∈ ran X := by
  have hh := psd_add_support_left (cp_psd : (P₀ : M₀).PosSemidef) h.subtract_psd
  have hp := col_in_ran (P₀ : M₀) p
  have hh' := hh hp
  simpa [cp_col] using hh'

theorem NormalizedSeed.pt_no_line {X : M₀} {i : Bool} (h : NormalizedSeed i X) :
    pVec ∉ ran (aft X) := no_shared_product h.matched h.range_has_line

noncomputable def glue (X₁ X₂ : M₀) : M₀ := X₁+aft X₂-P₀

theorem glue_repr (X₁ X₂ : M₀) : glue X₁ X₂ = (X₁-P₀)+aft X₂ := by
  unfold glue
  abel

theorem glue_repr_pt (X₁ X₂ : M₀) : aft (glue X₁ X₂) = aft X₁+(X₂-P₀) := by
  rw [glue, aft_sub, aft_add, aft_invol,aft_cp]
  abel

theorem scalar_cp_herm {c : ℂ} (hc : star c = c) :
    (c • (P₀ : M₀)).IsHermitian := by
  have hs : (P₀ : M₀)ᴴ = P₀ := cp_herm
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,hc,hs]

theorem remove_cp_scalar {U : S₀} {Z D : M₀}
    (hp : pVec ∉ U) (hZ : ∀ j, column Z j ∈ U) (hD : ∀ j, column D j ∈ U)
    (s k : ℂ) (h : Z = s • D + k • P₀) :
    k = 0 := by
  classical
  by_contra! hk
  have H := U.sub_mem (hZ p) (U.smul_mem s (hD p))
  have HE : column Z p - s • column D p = k • pVec := by
    rw [h]
    ext i
    have hcp := congrFun (cp_col (p : I)) i
    simpa [column] using (show
      (s * D i p+k * (P₀ : M₀) i p)-s*D i p = k*pVec i from by
        have hcp' : (P₀ : M₀) i p = pVec i := by simpa [column] using hcp
        rw [hcp']; ring)
  rw [HE] at H
  have hh := U.smul_mem k⁻¹ H
  rw [smul_smul,inv_mul_cancel₀ hk,one_smul] at hh
  exact hp hh

/-- Arbitrary normalized rectangles, not a concrete certificate. This is
the full gluing support-rigidity assertion over complex entries. -/
theorem glue_rigid {X₁ X₂ : M₀}
    (A : NormalizedSeed false X₁) (B : NormalizedSeed true X₂) :
    rigid (glue X₁ X₂) := by
  classical
  intro Z hZ hz0 ht0
  let D₁ := X₁-P₀
  let D₂ := X₂-P₀
  let Y₁ := aft X₁
  let Y₂ := aft X₂
  have hD₁ := supported_range_of_matRect (sub_rect A.rect_support (cp_rect false))
  have hD₂ := supported_range_of_matRect (sub_rect B.rect_support (cp_rect true))
  have hY₁ := supported_range_of_matRect (aft_rect A.rect_support)
  have hY₂ := supported_range_of_matRect (aft_rect B.rect_support)
  rw [glue_repr,psd_ran_add A.subtract_psd B.ppt_other] at hz0
  rw [glue_repr_pt,psd_ran_add A.ppt_other B.subtract_psd] at ht0
  have van (x y : I) (hx : priv false x) (hy : priv true y) :=
    no_private_cross hZ A.range_sub_le A.range_has_line A.matched hD₁ hY₂ hY₁ hD₂ hz0 ht0 x y hx hy
  obtain ⟨Z₁,Z₂,hZZ,hZH₁,hZH₂,hZU,hZV⟩ :=
    hermitian_split hZ hD₁ hY₂ A.subtract_no_line B.pt_no_line hz0
      (fun x y hx hy => (van x y hx hy).1)
  obtain ⟨W₁,W₂,hWW,hWH₁,hWH₂,hWU,hWV⟩ :=
    hermitian_split (aft_herm hZ) hY₁ hD₂ A.pt_no_line B.subtract_no_line ht0
      (fun x y hx hy => (van x y hx hy).2)
  have difference : aft Z₁-W₁ = W₂-aft Z₂ := by
    have e := congrArg aft hZZ
    rw [aft_add,hWW] at e
    rw [sub_eq_sub_iff_add_eq_add]
    abel_nf at e ⊢
    exact e.symm
  let γ : ℂ := (aft Z₁-W₁) p p
  have hγ : star γ = γ := congrFun
    (congrFun ((aft_herm hZH₁).sub hWH₁) p) p
  have hRect₁ : matRect false (aft Z₁-W₁) := sub_rect
    (aft_rect (matRect_of_supported_cols hZH₁ hD₁ hZU))
    (matRect_of_supported_cols hWH₁ hY₁ hWU)
  have hRect₂ : matRect true (aft Z₁-W₁) := by
    rw [difference]
    exact sub_rect (matRect_of_supported_cols hWH₂ hD₂ hWV)
      (aft_rect (matRect_of_supported_cols hZH₂ hY₂ hZV))
  have hG₁ : aft Z₁-W₁ = γ • P₀ := shared_line_only hRect₁ hRect₂
  have hG₂ := difference.symm.trans hG₁
  have W1 : aft (Z₁-γ • P₀) = W₁ := by
    rw [aft_sub,aft_smul,aft_cp,← hG₁]
    abel
  have Z2 : aft (W₂-γ • P₀) = Z₂ := by
    rw [← hG₂]
    have eq : W₂-(W₂-aft Z₂) = aft Z₂ := by abel
    rw [eq,aft_invol]
  have s₁ (j : I) : column (Z₁-γ • P₀) j ∈ ran X₁ := by
    change column Z₁ j - γ • column P₀ j ∈ ran X₁
    rw [cp_col]
    exact Submodule.sub_mem _ (A.range_sub_le (hZU j))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ A.range_has_line))
  have s₂ (j : I) : column (W₂-γ • P₀) j ∈ ran X₂ := by
    change column W₂ j - γ • column P₀ j ∈ ran X₂
    rw [cp_col]
    exact Submodule.sub_mem _ (B.range_sub_le (hWV j))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ B.range_has_line))
  obtain ⟨c₁,hr₁,hs₁⟩ := A.rigid_seed _ (hZH₁.sub (scalar_cp_herm hγ)) s₁
    (by rw [W1]; exact hWU)
  obtain ⟨c₂,hr₂,hs₂⟩ := B.rigid_seed _ (hWH₂.sub (scalar_cp_herm hγ)) s₂
    (by rw [Z2]; exact hZV)
  have e₁ : Z₁ = c₁ • D₁ + (c₁+γ) • P₀ := by
    rw [sub_eq_iff_eq_add] at hs₁
    rw [hs₁]
    dsimp [D₁]
    rw [smul_sub,add_smul]
    abel
  have e₂ : W₂ = c₂ • D₂ + (c₂+γ) • P₀ := by
    rw [sub_eq_iff_eq_add] at hs₂
    rw [hs₂]
    dsimp [D₂]
    rw [smul_sub,add_smul]
    abel
  have c₁eq : c₁+γ=0 := remove_cp_scalar A.subtract_no_line hZU (col_in_ran D₁) _ _ e₁
  have c₂eq : c₂+γ=0 := remove_cp_scalar B.subtract_no_line hWV (col_in_ran D₂) _ _ e₂
  have equal : c₂=c₁ := add_right_cancel (c₂eq.trans c₁eq.symm)
  have core : W₂-γ • P₀ = c₁ • X₂ := by simpa [equal] using hs₂
  have z2eq : Z₂ = c₁ • Y₂ := by
    have hh := congrArg aft core
    rwa [Z2,aft_smul] at hh
  refine ⟨c₁,hr₁,?_⟩
  rw [hZZ,e₁,z2eq,c₁eq,zero_smul,add_zero,glue_repr]
  exact (smul_add c₁ D₁ Y₂).symm

#print axioms glue_rigid
end LeanSuite.GlueV10
