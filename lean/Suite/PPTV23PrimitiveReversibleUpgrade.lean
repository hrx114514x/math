import Suite.PPTV23ResetGeneratorIdentity

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem primitive_reversible_upgrade (G : L) (g : HSSelfAdjoint G)
    (u : G 1=0) (tr : ∀ X,(G X).trace=0)
    (cp : ∀ t≥0,(J (expGenerator G t)).PosSemidef)
    (t : ℝ) (tp : 0<t)
    (p : (ptWord (J (expGenerator G 1))).PosDef)
    (n : ¬productSeparable (J (expGenerator G t))) :
    ∃ G' : L, HSSelfAdjoint G' ∧
    (∀ s≥0, expGenerator G' s 1=1 ∧ (∀ X,(expGenerator G' s X).trace=X.trace) ∧
      (J (expGenerator G' s)).PosSemidef) ∧
    (ptWord (J (expGenerator G' 1))).PosDef ∧ ¬productSeparable (J (expGenerator G' t)) ∧
    Tendsto (fun s => J (expGenerator G' s)) atTop (𝓝 (J D)) := by
  let S := expGenerator G
  have su (s : ℝ) : S s 1=1 := expGenerator_unital G u s
  have st (s : ℝ) (X : M) : (S s X).trace=X.trace := expGenerator_trace_preserving G tr s X
  obtain ⟨w,w0,w1,h⟩ := mixDepolarize_nonEB (S t) (su t) (st t) 0 n
  let γ : ℝ := -Real.log w/t
  have gp : 0<γ := div_pos (neg_pos.mpr (Real.log_neg w0 w1)) tp
  let G' := generatorWithReset G γ
  have ee (s : ℝ) : expGenerator G' s = semigroupReset S γ s := expGenerator_with_reset G γ s u tr
  refine ⟨G',generatorWithReset_selfadjoint G γ g,?_,?_,?_,?_⟩
  · intro s hs
    rw [ee]
    let v := Real.exp (-(γ*s))
    obtain ⟨f,gg⟩ := mixDepolarize_balanced (S s) (su s) (st s) v
    refine ⟨f,gg,?_⟩
    have v1 : v≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg gp.le hs))
    unfold semigroupReset mixDepolarize
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    exact (LeanSuite.GlueV10.real_smul_psd v (Real.exp_pos _).le (cp s hs)).add
      (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr v1) depolarize_choi_rational_ppt.1)
  · rw [ee]
    let v := Real.exp (-(γ*1))
    have v1 : v≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have d : RationalPPTLink (J D) := depolarize_choi_rational_ppt
    unfold semigroupReset mixDepolarize
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear,ptWord_add,ptWord_smul,ptWord_smul,d.2.1]
    have pp : ((v:ℂ)•ptWord (J (S 1))).PosDef := by
      have vv := Real.exp_pos (-(γ*1))
      refine ⟨(LeanSuite.GlueV10.real_smul_psd v vv.le p.posSemidef).isHermitian,fun x hx => ?_⟩
      rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
      exact mul_pos (Complex.pos_iff.mpr ⟨by change 0<v; exact vv, by simp⟩ : 0<(v:ℂ)) (p.2 x hx)
    exact pp.add_posSemidef (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr v1) d.1)
  · rw [ee]
    have ww : Real.exp (-(γ*t))=w := by
      rw [show -(γ*t)=Real.log w by dsimp [γ]; field_simp,Real.exp_log w0]
    simpa [semigroupReset,ww,iterPositive] using h
  · simp_rw [ee]
    exact semigroupReset_limit S γ gp (fun s _ => st s) cp

#print axioms primitive_reversible_upgrade
end
end LeanSuite.PPTSlot
