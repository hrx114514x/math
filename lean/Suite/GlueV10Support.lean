import Suite.GlueV10Rect
import Mathlib.Data.Matrix.Rank

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false
noncomputable section
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "S₀" => Submodule ℂ (I → ℂ)
local notation "P₀" => commonProjector

abbrev ran (A : M₀) : S₀ := LinearMap.range A.mulVecLin

theorem col_in_ran (Z : M₀) (j : I) : column Z j ∈ ran Z :=
  ⟨Pi.single j 1,Matrix.mulVec_single_one _ _⟩

theorem supported_range_of_matRect {Z : M₀} {i : Bool} (h : matRect i Z) :
    supported i (ran Z) := by
  intro v hv x hx
  rcases hv with ⟨w,rfl⟩
  change ∑ j, Z x j * w j = 0
  simp [h x _ (Or.inl hx)]

theorem cp_col (j : I) : column (P₀ : M₀) j = pVec j • pVec := by
  ext i
  change pVec i * pVec j = pVec j * pVec i
  ring

theorem cp_mulvec (v : I → ℂ) :
    (P₀ : M₀).mulVecLin v = (pVec ⬝ᵥ v) • pVec := by
  ext i
  change (∑ j, (pVec i * pVec j) * v j) = (∑ j, pVec j * v j) * pVec i
  rw [mul_comm _ (pVec i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cp_psd : (P₀ : M₀).PosSemidef := by
  classical
  constructor
  · exact cp_herm
  intro z
  have hp : ∀ i : I, star (pVec i) = pVec i := by
    intro i
    by_cases h : i = p
    · subst i; simp
    · simp [pVec_else i h]
  have hh : star z ⬝ᵥ (pVec : I → ℂ) = star (pVec ⬝ᵥ z) := by
    unfold dotProduct
    rw [star_sum]
    simp only [star_mul', hp, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← Matrix.mulVecLin_apply,cp_mulvec,dotProduct_smul,hh,smul_eq_mul]
  rw [mul_comm]
  exact star_mul_self_nonneg (pVec ⬝ᵥ z)

theorem cp_range : ran (P₀ : M₀) = ℂ ∙ (pVec : I → ℂ) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w,rfl⟩ := hv
    rw [cp_mulvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa [cp_col] using col_in_ran (P₀ : M₀) p

theorem add_ran_le (A B : M₀) : ran (A+B) ≤ ran A ⊔ ran B := by
  intro v hv
  obtain ⟨w,rfl⟩ := hv
  rw [Matrix.mulVecLin_add,LinearMap.add_apply]
  exact Submodule.add_mem _ ((le_sup_left : ran A ≤ ran A ⊔ ran B) ⟨w,rfl⟩)
    ((le_sup_right : ran B ≤ ran A ⊔ ran B) ⟨w,rfl⟩)

theorem psd_ran_add {A B : M₀} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ran (A+B) = ran A ⊔ ran B := by
  classical
  let R := ran (A+B)
  obtain ⟨g,hg⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let T : M₀ := LinearMap.toMatrix' (R.subtype.comp g)
  have TM : T.mulVecLin = R.subtype.comp g := Matrix.toLin'_toMatrix' _
  have eT : T*(A+B) = A+B := by
    apply (LinearMap.toMatrix' : ((I → ℂ) →ₗ[ℂ] I → ℂ) ≃ₗ[ℂ] M₀).symm.injective
    change (T*(A+B)).mulVecLin = (A+B).mulVecLin
    apply LinearMap.ext
    intro v
    rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,TM]
    exact congrArg Subtype.val (LinearMap.congr_fun hg
      ⟨(A+B).mulVecLin v, (show (A+B).mulVecLin v ∈ R from ⟨v,rfl⟩)⟩)
  have et : (1-T)*(A+B) = 0 := by rw [sub_mul,one_mul,eT,sub_self]
  have eA := LeanSuite.Glue55.psd_summand_left_zero ha hb (1-T) et
  have eB := LeanSuite.Glue55.psd_summand_left_zero hb ha (1-T) (by rw [add_comm B A]; exact et)
  apply le_antisymm (add_ran_le A B)
  apply sup_le <;> intro v hv <;> rcases hv with ⟨w,rfl⟩
  · rw [sub_mul,one_mul,sub_eq_zero] at eA
    change A.mulVecLin w ∈ R
    have vec := congrArg (fun Z : M₀ => Z.mulVecLin w) eA
    change A.mulVecLin w = (T*A).mulVecLin w at vec
    rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,TM] at vec
    rw [vec]
    exact (g (A.mulVecLin w)).prop
  · rw [sub_mul,one_mul,sub_eq_zero] at eB
    change B.mulVecLin w ∈ R
    have vec := congrArg (fun Z : M₀ => Z.mulVecLin w) eB
    change B.mulVecLin w = (T*B).mulVecLin w at vec
    rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,TM] at vec
    rw [vec]
    exact (g (B.mulVecLin w)).prop

theorem psd_add_support_left {A B : M₀} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ran A ≤ ran (A+B) := by rw [psd_ran_add ha hb]; exact le_sup_left

theorem side_ran_disjoint {U V : S₀} (hU : supported false U) (hV : supported true V)
    (hpU : pVec ∉ U) : Disjoint U V := by
  classical
  rw [Submodule.disjoint_def]
  intro v vu vv
  have hv : v = (v p) • pVec := by
    ext i
    by_cases h : i = p
    · subst i; simp
    · by_cases hu : rect false i
      · have h' : ¬ rect true i := fun ht => h (rect_inter _ hu ht)
        simp [hV v vv i h',h]
      · simp [hU v vu i hu,h]
  have hh : v p = 0 := by
    by_contra! hn
    have e : (v p)⁻¹ • v = pVec := by
      calc
        _ = (v p)⁻¹ • ((v p) • pVec) := congrArg (fun w : I → ℂ => (v p)⁻¹ • w) hv
        _ = pVec := by rw [smul_smul, inv_mul_cancel₀ hn,one_smul]
    exact hpU (e ▸ U.smul_mem _ vu)
  rw [hv,hh,zero_smul]

theorem rank_as_range (A : M₀) : A.rank = Module.finrank ℂ (ran A) := by
  change A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin)
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.range_mulVecLin]

theorem psd_disjoint_rank_add {A B : M₀}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (d : Disjoint (ran A) (ran B)) :
    (A+B).rank = A.rank+B.rank := by
  rw [rank_as_range,rank_as_range,rank_as_range]
  have he := congrArg (fun U : S₀ => Module.finrank ℂ U) (psd_ran_add ha hb)
  change Module.finrank ℂ (ran (A+B)) = Module.finrank ℂ (↥(ran A ⊔ ran B : S₀)) at he
  rw [he]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (ran A) (ran B)
  rwa [d.eq_bot,finrank_bot,add_zero] at e

theorem pVec_ne_zero : (pVec : I → ℂ) ≠ 0 := by
  intro h; have h' := congrFun h p; simpa using h'

theorem cp_rank : (P₀ : M₀).rank = 1 := by
  rw [rank_as_range,cp_range]
  exact finrank_span_singleton pVec_ne_zero

theorem psd_normalized_rank {X : M₀}
    (hD : (X-P₀).PosSemidef) (hp : pVec ∉ ran (X-P₀)) :
    (X-P₀).rank+1 = X.rank := by
  have hd : Disjoint (ran (X-P₀)) (ran (P₀ : M₀)) := by
    rw [cp_range]
    exact Submodule.disjoint_span_singleton.mpr (fun h => False.elim (hp h))
  have e := psd_disjoint_rank_add hD cp_psd hd
  rw [sub_add_cancel,cp_rank] at e
  exact e.symm

#print axioms psd_ran_add
#print axioms psd_normalized_rank
end
end LeanSuite.GlueV10
