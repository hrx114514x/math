import Suite.GlueV10Matched

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {A₁ A₂ B₁ B₂ : Type}
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "S₀" => Submodule ℂ (I → ℂ)

noncomputable def mask (i : Bool) : (I → ℂ) →ₗ[ℂ] (I → ℂ) := by
  classical
  refine {
    toFun := fun v j => if priv i j then v j else 0
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y; ext j; by_cases h : priv i j <;> simp [h]
  · intro c x; ext j; by_cases h : priv i j <;> simp [h]

@[simp] theorem mask_in {i : Bool} {j : I} (hj : priv i j) (v : I → ℂ) :
    mask i v j = v j := by classical simp [mask,hj]
@[simp] theorem mask_out {i : Bool} {j : I} (hj : ¬ priv i j) (v : I → ℂ) :
    mask i v j = 0 := by classical simp [mask,hj]

theorem mask_recoverable (i : Bool) (U : S₀)
    (hs : supported i U) (hp : pVec ∉ U) :
    ∃ g : (I → ℂ) →ₗ[ℂ] U, g.comp ((mask i).comp U.subtype) = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have huv : u.val = (u.val p) • pVec := by
    ext j
    by_cases hj : j = p
    · subst j; simp
    · by_cases hrect : rect i j
      · have h := congrFun hu j
        change mask i u.val j = 0 at h
        rw [mask_in ⟨hrect,hj⟩] at h
        simp [pVec_else j hj,h]
      · simp [pVec_else j hj,hs _ u.prop _ hrect]
  have hp0 : u.val p = 0 := by
    by_contra! hn
    have heq : (u.val p)⁻¹ • u.val = pVec := by
      calc
        _ = (u.val p)⁻¹ • ((u.val p) • pVec) := congrArg (fun x : I → ℂ => (u.val p)⁻¹ • x) huv
        _ = pVec := by rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
    exact hp (heq ▸ U.smul_mem (u.val p)⁻¹ u.prop)
  apply Subtype.ext
  simpa [hp0] using huv

theorem mask_vanish_on_other (i : Bool) {V : S₀} (hs : supported (!i) V)
    {v : I → ℂ} (hv : v ∈ V) :
    mask i v = 0 := by
  ext j
  by_cases h : priv i j
  · rw [mask_in h]
    refine hs _ hv _ fun hj => h.2 ?_
    cases i
    · exact rect_inter _ h.1 hj
    · exact rect_inter _ hj h.1
  · rw [mask_out h]; rfl

section finite
noncomputable section
local instance decPriv (i : Bool) (j : I) : Decidable (priv i j) :=
  Classical.propDecidable _
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]

theorem mask_matrix (i : Bool) :
    LinearMap.toMatrix' (mask i : (I → ℂ) →ₗ[ℂ] (I → ℂ)) =
      Matrix.diagonal (fun j : I => if priv i j then (1 : ℂ) else 0) := by
  classical
  ext j k
  rw [LinearMap.toMatrix'_apply]
  by_cases h : priv i j
  · rw [mask_in h]
    by_cases eq : j = k
    · subst k; simp [h]
    · simp [Pi.single_apply,Matrix.diagonal_apply,h,eq,Ne.symm eq]
  · rw [mask_out h]
    by_cases eq : j = k
    · subst k; simp [h]
    · simp [Matrix.diagonal_apply,eq]

theorem mask_herm (i : Bool) :
    (LinearMap.toMatrix' (mask i : (I → ℂ) →ₗ[ℂ] (I → ℂ))).IsHermitian := by
  classical
  rw [mask_matrix]
  unfold Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext j
  change star (if priv i j then (1 : ℂ) else 0) = _
  by_cases h : priv i j <;> simp [h]

theorem masks_kill_cross {Z : M₀}
    (h : ∀ j k, priv false j → priv true k → Z j k = 0) :
    LinearMap.toMatrix' (mask false) * Z * LinearMap.toMatrix' (mask true) = 0 := by
  classical
  rw [mask_matrix,mask_matrix]
  ext j k
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hj : priv false j <;> by_cases hk : priv true k <;> simp [hj,hk,h]

private theorem matrix_of_mulVecLin (f : (I → ℂ) →ₗ[ℂ] (I → ℂ)) :
    (LinearMap.toMatrix' f).mulVecLin = f := Matrix.toLin'_toMatrix' f

private theorem lin_inj : Function.Injective (Matrix.mulVecLin : M₀ → _) :=
  (LinearMap.toMatrix').symm.injective

private theorem col_eq_mulVec (Z : M₀) (j : I) :
    column Z j = Z.mulVecLin (Pi.single j 1) :=
  (Matrix.mulVec_single_one _ _).symm

theorem column_support_iff (Z : M₀) (U : S₀) :
    (∀ j, column Z j ∈ U) ↔ LinearMap.range Z.mulVecLin ≤ U := by
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  constructor
  · intro h x hx
    rcases hx with ⟨j,rfl⟩
    exact h j
  · intro h j
    exact h (show column Z j ∈ Set.range Z.col from ⟨j,rfl⟩)

/-- Hermitian splitting of a two-rectangle-supported perturbation.
The private blocks determine projections because each summand
misses the shared line. Both summands inherit full Hermitian symmetry. -/
theorem hermitian_split {Z : M₀} (hZ : Z.IsHermitian)
    {U V : S₀} (hU : supported false U) (hV : supported true V)
    (hpU : pVec ∉ U) (hpV : pVec ∉ V)
    (hz : ∀ j, column Z j ∈ U ⊔ V)
    (hcross : ∀ j k, priv false j → priv true k → Z j k = 0) :
    ∃ Z₁ Z₂ : M₀, Z = Z₁+Z₂ ∧ Z₁.IsHermitian ∧ Z₂.IsHermitian ∧
      (∀ j, column Z₁ j ∈ U) ∧ (∀ j, column Z₂ j ∈ V) := by
  classical
  have hZn : Zᴴ = Z := hZ
  obtain ⟨g,hg⟩ := mask_recoverable false U hU hpU
  obtain ⟨k,hk⟩ := mask_recoverable true V hV hpV
  let E := LinearMap.toMatrix' (U.subtype.comp g)
  let F := LinearMap.toMatrix' (V.subtype.comp k)
  let P := E * LinearMap.toMatrix' (mask false)
  let Q := F * LinearMap.toMatrix' (mask true)
  have pval (v : I → ℂ) : P.mulVecLin v = (g (mask false v)).val := by
    simp [P,E,matrix_of_mulVecLin]
  have qval (v : I → ℂ) : Q.mulVecLin v = (k (mask true v)).val := by
    simp [Q,F,matrix_of_mulVecLin]
  have fixed : (P+Q)*Z = Z := by
    apply lin_inj
    apply LinearMap.ext
    intro v
    have hv : Z.mulVecLin v ∈ U ⊔ V := (column_support_iff Z _).mp hz ⟨v,rfl⟩
    obtain ⟨u,hu,w,hw,huw⟩ := Submodule.mem_sup.mp hv
    have gu : g (mask false u) = (⟨u,hu⟩ : U) := by
      exact LinearMap.congr_fun hg ⟨u,hu⟩
    have kw : k (mask true w) = (⟨w,hw⟩ : V) := by
      exact LinearMap.congr_fun hk ⟨w,hw⟩
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_add,
      LinearMap.add_apply, pval, qval, ← huw]
    simp only [map_add,
      mask_vanish_on_other false hV hw, mask_vanish_on_other true hU hu,
      add_zero, zero_add, gu, kw]
  have bigfix : ((P+Q)*Z)*(P+Q)ᴴ = Z := by
    rw [fixed]
    have hf := congrArg Matrix.conjTranspose fixed
    simpa only [Matrix.conjTranspose_mul,hZn] using hf
  have hzero : P*Z*Qᴴ = 0 := by
    change E * _ * Z * (F * _)ᴴ = 0
    rw [Matrix.conjTranspose_mul, mask_herm true]
    calc
      _ = E * (LinearMap.toMatrix' (mask false) * Z *
          LinearMap.toMatrix' (mask true)) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [masks_kill_cross hcross,mul_zero,zero_mul]
  have hzrev : Q*Z*Pᴴ = 0 := by
    have hf := congrArg Matrix.conjTranspose hzero
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hZn,Matrix.conjTranspose_zero,Matrix.mul_assoc] using hf
  refine ⟨P*Z*Pᴴ,Q*Z*Qᴴ,?_,?_,?_,?_,?_⟩
  · rw [Matrix.add_mul,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      hzero,hzrev,add_zero,zero_add] at bigfix
    exact bigfix.symm
  · unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hZn,Matrix.mul_assoc]
  · unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hZn,Matrix.mul_assoc]
  · intro j
    rw [col_eq_mulVec, Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_mul,
      LinearMap.comp_apply,pval]
    exact Subtype.prop _
  · intro j
    rw [col_eq_mulVec, Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_mul,
      LinearMap.comp_apply,qval]
    exact Subtype.prop _

#print axioms hermitian_split
end
end finite
end LeanSuite.GlueV10
