import Suite.GlueV10Support

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J : Type} [Fintype J]

noncomputable def form (X : Matrix J J ℂ) (v w : J → ℂ) : ℂ := star v ⬝ᵥ (X *ᵥ w)

theorem form_conj {X : Matrix J J ℂ} (hX : X.IsHermitian) (v w : J → ℂ) :
    star (form X v w) = form X w v := by
  simp only [form,dotProduct,Matrix.mulVec,star_sum,star_mul',Pi.star_apply,star_star]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hh : star (X i j) = X j i := congrFun (congrFun hX j) i
  rw [hh]
  ring

theorem form_subR (X : Matrix J J ℂ) (a b c : J → ℂ) :
    form X a (b-c) = form X a b-form X a c := by
  simp only [form,Matrix.mulVec_sub,dotProduct_sub]

theorem form_subL (X : Matrix J J ℂ) (a b c : J → ℂ) :
    form X (a-b) c = form X a c-form X b c := by
  simp only [form,star_sub,sub_dotProduct]

theorem form_smulR (X : Matrix J J ℂ) (a b : J → ℂ) (r : ℂ) :
    form X a (r • b) = r * form X a b := by
  change star a ⬝ᵥ (X *ᵥ (r • b)) = _
  rw [Matrix.mulVec_smul,dotProduct_smul]
  rfl

theorem form_smulL (X : Matrix J J ℂ) (a b : J → ℂ) (r : ℂ) :
    form X (r • a) b = star r * form X a b := by
  simp only [form,star_smul,smul_dotProduct,smul_eq_mul]

theorem form_subM (X Y : Matrix J J ℂ) (a b : J → ℂ) :
    form (X-Y) a b = form X a b-form Y a b := by
  simp only [form,Matrix.sub_mulVec,dotProduct_sub]

theorem form_smulM (X : Matrix J J ℂ) (a b : J → ℂ) (r : ℂ) :
    form (r • X) a b = r * form X a b := by
  simp only [form,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]

theorem real_mul_complex_nonneg (r : ℝ) {z : ℂ} (hr : 0 ≤ r) (hz : 0 ≤ z) :
    0 ≤ (r:ℂ)*z := by
  obtain ⟨hp,hi⟩ := Complex.nonneg_iff.mp hz
  apply Complex.nonneg_iff.mpr
  constructor
  · simpa [Complex.mul_re] using mul_nonneg hr hp
  · simp [Complex.mul_im,← hi]

theorem real_smul_psd (r : ℝ) (hr : 0 ≤ r) {X : Matrix J J ℂ} (hX : X.PosSemidef) :
    ((r:ℂ) • X).PosSemidef := by
  refine ⟨?_,?_⟩
  · have hh : Xᴴ = X := hX.isHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,hh]
    simp
  · intro v
    change 0 ≤ form ((r:ℂ) • X) v v
    rw [form_smulM]
    exact real_mul_complex_nonneg r hr (hX.2 v)

end generic

section rectangles
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "P₀" => commonProjector

theorem star_pVec : star (pVec : I → ℂ) = pVec := by
  ext i
  change star (pVec i) = pVec i
  by_cases h : i = p
  · subst i; simp
  · simp [h]

theorem dot_p_conj (v : I → ℂ) :
    star v ⬝ᵥ (pVec : I → ℂ) = star ((pVec : I → ℂ) ⬝ᵥ v) := by
  simp only [dotProduct,star_sum,star_mul']
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (star_pVec : star (pVec : I → ℂ) = pVec) i
  change star (pVec i) = pVec i at h
  rw [h,mul_comm]
  rfl

theorem form_cp (v : I → ℂ) : form (P₀ : M₀) v v =
    star ((pVec : I → ℂ) ⬝ᵥ v) * ((pVec : I → ℂ) ⬝ᵥ v) := by
  unfold form
  rw [← Matrix.mulVecLin_apply,cp_mulvec,dotProduct_smul,dot_p_conj,smul_eq_mul,mul_comm]

/-- Actual rank-one maximal subtraction. The supplied projector direction
is in the range; its absence from the reduced support is a conclusion,
not a seed premise. Formula for d is wᴴ X w with Xw=p. -/
theorem maximal_common_projector_scale {X : M₀} (hX : X.PosSemidef)
    (hp : pVec ∈ ran X) :
    ∃ d : ℝ, 0 < d ∧
      let Y := (d:ℂ) • X
      (Y-P₀).PosSemidef ∧ pVec ∉ ran (Y-P₀) ∧
      (∀ t : ℝ, (Y-(t:ℂ) • P₀).PosSemidef ↔ t ≤ 1) := by
  classical
  obtain ⟨w,hw⟩ := hp
  have hw' : X *ᵥ w = pVec := hw
  have hn : form X w w ≠ 0 := by
    intro he
    exact pVec_ne_zero (hw'.symm.trans ((hX.dotProduct_mulVec_zero_iff w).mp he))
  have hpos : 0 < form X w w := lt_of_le_of_ne (hX.2 w) hn.symm
  obtain ⟨d,hd⟩ := Complex.conj_eq_iff_real.mp (form_conj hX.isHermitian w w)
  have hd' : form X w w = (d:ℂ) := hd
  have dp : 0 < d := by exact_mod_cast (hd' ▸ hpos)
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have dw : (pVec : I → ℂ) ⬝ᵥ w = (d:ℂ) := by
    have t : star ((pVec : I → ℂ) ⬝ᵥ w) = (d:ℂ) := by
      rw [← dot_p_conj,← hw']
      exact hd'
    calc
      _ = star (star ((pVec : I → ℂ) ⬝ᵥ w)) := (star_star _).symm
      _ = star (d:ℂ) := congrArg star t
      _ = (d:ℂ) := Complex.conj_ofReal d
  let Y := (d:ℂ) • X
  let D := Y-P₀
  have hDH : D.IsHermitian := (real_smul_psd d dp.le hX).isHermitian.sub
    (cp_herm : (P₀ : M₀).IsHermitian)
  have hD : D.PosSemidef := by
    refine ⟨hDH,?_⟩
    intro v
    let c := (pVec : I → ℂ) ⬝ᵥ v
    let r := c/(d:ℂ)
    have hsr : star r = star c/(d:ℂ) := by simp [r,star_div₀]
    have hvc : form X v w = star c := by
      rw [form,hw']
      exact dot_p_conj v
    have hwc : form X w v = c := by
      rw [← form_conj hX.isHermitian v w,hvc,star_star]
    have A : form D v v = (d:ℂ) * form X (v-r • w) (v-r • w) := by
      dsimp only [D,Y]
      rw [form_subM,form_smulM,form_cp]
      change (d:ℂ) * form X v v - star c*c = _
      simp only [form_subL,form_subR,form_smulR,form_smulL,hwc,hvc,hd',hsr]
      dsimp [r]
      field_simp [dn]
      <;> ring
    change 0 ≤ form D v v
    rw [A]
    exact real_mul_complex_nonneg d dp.le (hX.2 _)
  have kw : D *ᵥ w = 0 := by
    dsimp only [D,Y]
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,hw',
      ← Matrix.mulVecLin_apply,cp_mulvec,dw,sub_self]
  have hf : pVec ∉ ran D := by
    intro hy
    obtain ⟨v,hv⟩ := hy
    have hl : form D w v = (d:ℂ) := by
      change star w ⬝ᵥ (D.mulVecLin v) = _
      rw [hv,dot_p_conj,dw]
      simp
    have hr : form D v w = 0 := by rw [form,kw,dotProduct_zero]
    have he := form_conj hDH v w
    rw [hl,hr,star_zero] at he
    exact dn he.symm
  refine ⟨d,dp,hD,hf,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have he : 0 ≤ form (Y-(t:ℂ) • P₀) w w := ht.2 _
    dsimp only [Y] at he
    simp only [form_subM,form_smulM,form_cp,hd',dw] at he
    have e := (Complex.nonneg_iff.mp he).1
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,add_zero,sub_zero] at e
    have e' : 0 ≤ (1-t)*(d*d) := by nlinarith only [e]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left e' (mul_pos dp dp))
  · intro ht
    have he : Y-(t:ℂ) • P₀ = D+((1-t:ℝ):ℂ) • P₀ := by
      push_cast
      rw [sub_smul,one_smul]
      dsimp only [D]
      abel
    rw [he]
    exact hD.add (real_smul_psd (1-t) (sub_nonneg.mpr ht) cp_psd)

#print axioms maximal_common_projector_scale
end rectangles
end LeanSuite.GlueV10
