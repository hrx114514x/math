import Suite.GlueV10Rigidity
import Suite.GlueV11Normalize

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂

theorem ran_smul_of_ne_zero {X : M₀} {r : ℂ} (hr : r ≠ 0) :
    ran (r • X) = ran X := by
  ext v; constructor
  · rintro ⟨a,rfl⟩
    refine ⟨r • a, ?_⟩
    change X *ᵥ (r • a) = (r • X) *ᵥ a
    rw [Matrix.mulVec_smul,Matrix.smul_mulVec_assoc]
  · rintro ⟨a,rfl⟩
    refine ⟨r⁻¹ • a,?_⟩
    change (r • X) *ᵥ (r⁻¹ • a) = X *ᵥ a
    rw [Matrix.smul_mulVec_assoc,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hr,one_smul]

noncomputable def projector (v : I → ℂ) : M₀ := fun i j => v i * star (v j)

theorem projector_herm (v : I → ℂ) : (projector v).IsHermitian := by
  ext i j
  change star (v j * star (v i)) = v i * star (v j)
  rw [star_mul',star_star,mul_comm]

theorem projector_col (v : I → ℂ) (j : I) :
    column (projector v) j = star (v j) • v := by
  ext i
  change v i * star (v j) = star (v j) * v i
  ring

theorem projector_pt_product (a : Part A₁ A₂ → ℂ) (b : Part B₁ B₂ → ℂ) :
    aft (projector (prodv a b)) = projector (prodv (fun k => star (a k)) b) := by
  ext i j
  simp only [aft,projector,prodv, star_mul',star_star]
  ring

theorem projector_rank_le_one (v : I → ℂ) : (projector v).rank ≤ 1 := by
  rw [rank_as_range]
  have h : ran (projector v) ≤ ℂ ∙ v := by
    change LinearMap.range (projector v).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    intro w hw
    rcases hw with ⟨j,rfl⟩
    change column (projector v) j ∈ _
    rw [projector_col]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  apply (Submodule.finrank_mono h).trans
  by_cases hz : v = 0
  · have hbot : (ℂ ∙ v) = ⊥ := Submodule.span_singleton_eq_bot.mpr hz
    rw [hbot,finrank_bot]
    decide
  · rw [finrank_span_singleton hz]

theorem projector_ne_zero {v : I → ℂ} (hn : v ≠ 0) :
    projector v ≠ 0 := by
  intro hz
  have hh : ∃ j, v j ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := hh
  have t := congrFun (congrFun hz j) j
  change v j * star (v j) = 0 at t
  exact (mul_ne_zero hj (star_ne_zero.mpr hj)) t

/-- A rank above one and the full complex support criterion exclude every
partially conjugate matched product; the projectors are tested over ℂ. -/
theorem noMatched_of_rigid {X : M₀} (h : rigid X) (hr : 1 < X.rank) :
    noMatched (ran X) (ran (aft X)) := by
  intro a b h0 h1
  by_contra! n
  let v := prodv a b
  have c0 (j : I) : column (projector v) j ∈ ran X := by
    rw [projector_col]
    exact Submodule.smul_mem _ _ h0
  have c1 (j : I) : column (aft (projector v)) j ∈ ran (aft X) := by
    change column (aft (projector (prodv a b))) j ∈ _
    rw [projector_pt_product,projector_col]
    exact Submodule.smul_mem _ _ h1
  obtain ⟨r,_,he⟩ := h _ (projector_herm v) c0 c1
  have r0 : r ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact projector_ne_zero (v := v) n he
  have hrk := projector_rank_le_one v
  have hRank : (r • X).rank = X.rank := by
    rw [rank_as_range,rank_as_range,ran_smul_of_ne_zero r0]
  rw [he,hRank] at hrk
  omega

theorem rigid_smul_positive {X : M₀} (hX : rigid X) (d : ℝ) (hd : 0 < d) :
    rigid ((d:ℂ) • X) := by
  have ne : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  intro Z hZ h0 h1
  rw [ran_smul_of_ne_zero ne] at h0
  rw [aft_smul,ran_smul_of_ne_zero ne] at h1
  obtain ⟨r,hr,h⟩ := hX _ hZ h0 h1
  refine ⟨r/(d:ℂ),?_,?_⟩
  · simpa only [star_div₀,hr,Complex.star_def,Complex.conj_ofReal]
  · rw [h,smul_smul,div_mul_cancel₀ _ ne]

theorem matRect_smul {X : M₀} {i : Bool} (h : matRect i X) (c : ℂ) :
    matRect i (c • X) := by
  intro j k hh
  change c * X j k = 0
  rw [h j k hh,mul_zero]

/-- Every full-support-rigid rank>1 positive seed already placed on a
coordinate rectangle and containing the common product direction can be
scaled to exactly the package used by the gluing theorem. -/
theorem exists_normalized_coordinate_seed {X : M₀} {i : Bool}
    (hX : X.PosSemidef) (hTX : (aft X).PosSemidef)
    (hRect : matRect i X) (hp : pVec ∈ ran X) (hRigid : rigid X) (hRank : 1 < X.rank) :
    ∃ d : ℝ, 0 < d ∧ NormalizedSeed i ((d:ℂ) • X) := by
  obtain ⟨d,hd,hPSD,hNo,_⟩ := maximal_common_projector_scale hX hp
  have ne : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨d,hd,⟨matRect_smul hRect _, ?_, hPSD,hNo,?_, rigid_smul_positive hRigid d hd⟩⟩
  · rw [aft_smul]
    exact real_smul_psd d hd.le hTX
  · rw [aft_smul,ran_smul_of_ne_zero ne,ran_smul_of_ne_zero ne]
    exact noMatched_of_rigid hRigid hRank

#print axioms exists_normalized_coordinate_seed
end LeanSuite.GlueV10
