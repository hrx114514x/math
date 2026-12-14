import Suite.GlueV10Rigidity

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

theorem NormalizedSeed.ne_zero {i : Bool} {X : M₀} (h : NormalizedSeed i X) :
    X ≠ 0 := by
  intro hh
  have q := h.range_has_line
  rw [hh] at q
  obtain ⟨v,hv⟩ := q
  rw [Matrix.mulVecLin_zero,LinearMap.zero_apply] at hv
  exact pVec_ne_zero hv.symm

theorem glue_nonzero {X₁ X₂ : M₀}
    (A : NormalizedSeed false X₁) (B : NormalizedSeed true X₂) :
    glue X₁ X₂ ≠ 0 := by
  intro he
  have r := congrArg aft he
  rw [aft_zero,glue_repr_pt] at r
  have h := LeanSuite.Glue55.psd_summand_left_zero A.ppt_other B.subtract_psd 1
    (by rwa [one_mul])
  rw [one_mul] at h
  have := congrArg aft h
  rw [aft_invol,aft_zero] at this
  exact A.ne_zero this

/-- Support rigidity implies cone extremality, including nonnegativity
of the proportionality constant for genuinely positive summands. -/
theorem cone_of_rigid {X : M₀} (hR : rigid X) (hX : X.PosSemidef) (hne : X ≠ 0)
    (Y Z : M₀) (h : Y+Z=X) (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hYT : (aft Y).PosSemidef) (hZT : (aft Z).PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ Y = (r:ℂ) • X := by
  classical
  have hy : ran Y ≤ ran X := by rw [← h]; exact psd_add_support_left hY hZ
  have hT : aft Y + aft Z = aft X := by rw [← aft_add,h]
  have hyt : ran (aft Y) ≤ ran (aft X) := by rw [← hT]; exact psd_add_support_left hYT hZT
  obtain ⟨c,hc,e⟩ := hR Y hY.isHermitian (fun j => hy (col_in_ran _ j)) (fun j => hyt (col_in_ran _ j))
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp hc
  have ex : ∃ v : I → ℂ, X *ᵥ v ≠ 0 := by
    by_contra! b
    apply hne
    ext i j
    have hh := congrFun (b (Pi.single j 1)) i
    rwa [Matrix.mulVec_single_one] at hh
  obtain ⟨v,hv⟩ := ex
  have hn : star v ⬝ᵥ (X *ᵥ v) ≠ 0 :=
    fun hh => hv ((hX.dotProduct_mulVec_zero_iff v).mp hh)
  have hp : 0 < star v ⬝ᵥ (X *ᵥ v) := lt_of_le_of_ne (hX.2 v) (Ne.symm hn)
  have hh := hY.2 v
  rw [e,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul] at hh
  refine ⟨r, ?_, e⟩
  have hn' := (Complex.nonneg_iff.mp hh).1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hn'
  exact nonneg_of_mul_nonneg_left hn' (Complex.pos_iff.mp hp).1

theorem glue_birank {X₁ X₂ : M₀}
    (A : NormalizedSeed false X₁) (B : NormalizedSeed true X₂) :
    (glue X₁ X₂).rank = X₁.rank+(aft X₂).rank-1 ∧
    (aft (glue X₁ X₂)).rank = (aft X₁).rank+X₂.rank-1 := by
  have hD₁ := supported_range_of_matRect (sub_rect A.rect_support (cp_rect false))
  have hD₂ := supported_range_of_matRect (sub_rect B.rect_support (cp_rect true))
  have hY₁ := supported_range_of_matRect (aft_rect A.rect_support)
  have hY₂ := supported_range_of_matRect (aft_rect B.rect_support)
  rw [glue_repr_pt,glue_repr, psd_disjoint_rank_add A.subtract_psd B.ppt_other
    (side_ran_disjoint hD₁ hY₂ A.subtract_no_line),
    psd_disjoint_rank_add A.ppt_other B.subtract_psd
    (side_ran_disjoint hY₁ hD₂ A.pt_no_line)]
  have h1 := psd_normalized_rank A.subtract_psd A.subtract_no_line
  have h2 := psd_normalized_rank B.subtract_psd B.subtract_no_line
  omega

/-- The original gluing formula on arbitrary coordinate-normalized seeds:
PPT, the exact two ranks, nonzero, and extremality in the full ambient
complex PPT cone (not just a real or block-supported subcone). -/
theorem normalized_gluing {X₁ X₂ : M₀}
    (A : NormalizedSeed false X₁) (B : NormalizedSeed true X₂) :
    let R := glue X₁ X₂
    R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧
    R.rank = X₁.rank+(aft X₂).rank-1 ∧
    (aft R).rank = (aft X₁).rank+X₂.rank-1 ∧
    (∀ Y Z : M₀, Y+Z=R → Y.PosSemidef → Z.PosSemidef →
      (aft Y).PosSemidef → (aft Z).PosSemidef →
      ∃ r : ℝ, 0 ≤ r ∧ Y = (r:ℂ) • R) := by
  dsimp
  have hR : (glue X₁ X₂).PosSemidef := by
    rw [glue_repr]; exact A.subtract_psd.add B.ppt_other
  have hT : (aft (glue X₁ X₂)).PosSemidef := by
    rw [glue_repr_pt]; exact A.ppt_other.add B.subtract_psd
  obtain ⟨h1,h2⟩ := glue_birank A B
  exact ⟨hR,hT,glue_nonzero A B,h1,h2,
    cone_of_rigid (glue_rigid A B) hR (glue_nonzero A B)⟩

#print axioms normalized_gluing
end LeanSuite.GlueV10
