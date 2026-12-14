import Suite.PPTV15QuantitativeUniversal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B R F : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F
local notation "D" => (R→A)
local notation "Y" => (R→B)
local notation "form" => LeanSuite.GlueV10.form

/-- Actual common-reference normalization and the whole ordinary
difference-subspace trace bound after the manuscript transition. -/
theorem actual_normalized_quantitative_transition (a : A→ℚ) (ha : (fun i => (a i:ℂ))≠0)
    (U : F→Submodule ℂ (A→ℂ)) (hU : ∀ i, RationalColumnSpan (U i))
    (q₀ : AllTests (R:=R) (fun d => (a d:ℂ)) U)
    (PA : F→Matrix A A ℂ) (PB : F→Matrix B B ℂ)
    (hPA : ∀ i, (PA i).IsHermitian) (hPAi : ∀ i, PA i*PA i=PA i)
    (hPB : ∀ i, (PB i).IsHermitian) (hPBi : ∀ i, PB i*PB i=PB i)
    (hfixOld : ∀ i x, x∈U i → PA i*ᵥx=x)
    (C₀ : ℝ) (hC₀ : 0≤C₀) (N : ℕ)
    (X : ℝ→Matrix (A×B) (A×B) ℂ) (δ T : ℝ) (hδ : 0<δ) (hT : 0≤T)
    (hX : ∀ t, 0<t → t≤δ → (X t).PosSemidef)
    (hPT : ∀ t, 0<t → t≤δ → ptWord (X t)=X t)
    (hRat : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤δ → EntryRat (X (t:ℝ)))
    (hpair : ∀ t, 0<t → t≤δ → ∀ i, ((PA i ⊗ₖ PB i)*X t).trace.re≤C₀*t^N)
    (htr : ∀ t, 0<t → t≤δ → (X t).trace.re≤T/t)
    (hα : ∀ t, 0<t → t≤δ → form (bobMarginal (X t)) (fun d => (a d:ℂ)) (fun d => (a d:ℂ))=1) :
    let α : A→ℂ := fun d => (a d:ℂ)
    let Q := AllTests (R:=R) α U
    let L := Q×H
    let a₀ := ordinaryAnchor α U q₀
    let Pdiff := actualSubspaceProjector (diffSpace a₀ (ordinaryAnchor α U))
    ∃ Jc : ℚ→Matrix (L×D) (L×D) ℂ, ∃ ε C K G : ℝ, 0<ε ∧ 0≤C ∧ 0≤K ∧ 0≤G ∧
      ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
        let Ct := Jc t
        let Z := entryContract Ct (partyTensorPower fun _ : R => X (t:ℝ))
        let W := normalizeAtAnchor Z a₀
        Ct.PosSemidef ∧ ptWord Ct=Ct ∧ ptLabel Ct=Ct ∧ EntryRat Ct ∧
        W.PosSemidef ∧ ptWord W=W ∧ ptLabel W=W ∧ EntryRat W ∧
        form (bobMarginal W) a₀ a₀=1 ∧ W.trace.re≤C/(t:ℝ)^5 ∧
        (Pdiff*bobMarginal W).trace.re≤K*(t:ℝ) ∧
        (∀ h : H, ((ordinaryTypeProjector α U h ⊗ₖ ordinaryBobProjector PB h)*W).trace.re
          ≤G*((t:ℝ)^N/(t:ℝ)^4)) :=  by
  classical
  dsimp only
  let α : A→ℂ := fun d => (a d:ℂ)
  let L := AllTests (R:=R) α U×H
  let a₀ := ordinaryAnchor α U q₀
  let Pdiff := actualSubspaceProjector (diffSpace a₀ (ordinaryAnchor α U))
  obtain ⟨Jc,ε,C,K,G,hε,hC,hK,hG,hZ⟩ := actual_quantitative_universal_transition (R:=R) a ha U hU
    PA PB hPA hPAi hPB hPBi hfixOld C₀ hC₀ N X δ T hδ hT hX hPT hRat hpair htr hα
  let Z (t : ℚ) := entryContract (Jc t) (partyTensorPower fun _ : R => X (t:ℝ))
  obtain ⟨E,hE,hD⟩ := actual_ordinary_difference_projection_trace α U q₀ Z ε (2*K) (by positivity)
    (fun t ht hte => (hZ t ht hte).2.2.2.2.1)
    (fun t ht hte => (hZ t ht hte).2.2.2.2.2.2.2.2.1)
    (fun t ht hte q hq => (hZ t ht hte).2.2.2.2.2.2.2.2.2.2.2.2 q₀ q (Ne.symm hq))
  let e := min ε (1/(2*(K+1)))
  have e0 : 0<e := lt_min hε (by positivity)
  refine ⟨Jc,e,2*C,2*E,2*G,e0,by positivity,by positivity,by positivity,fun t ht hte => ?_⟩
  have htε : (t:ℝ)≤ε := hte.trans (min_le_left _ _)
  obtain ⟨cp,cW,cL,cRat,zp,zW,zL,zRat,_,zord,ztr,znear,_⟩ := hZ t ht htε
  have hsmall : K*(t:ℝ)≤1/2 := by
    have hh := hte.trans (min_le_right ε (1/(2*(K+1))))
    have hb := (le_div_iff₀ (show 0<2*(K+1) by positivity)).mp hh
    nlinarith
  have hval : 1/2≤anchorMarginalValue (Z t) a₀ := by
    have hh := neg_le_of_abs_le (znear q₀)
    change 1/2≤(form (bobMarginal (Z t)) a₀ a₀).re
    change -(K*(t:ℝ))≤(form (bobMarginal (Z t)) a₀ a₀).re-1 at hh
    linarith
  obtain ⟨wp,wW,wL,wa,wt⟩ := normalizeAtAnchor_checked (Z t) a₀ zp zW zL hval
  have ar (i : L) : CoeffRat (a₀ i) := by
    unfold a₀
    rw [ordinaryAnchor_coordinates]
    split_ifs <;> first | exact coeffRat_one | exact coeffRat_zero
  refine ⟨cp,cW,cL,cRat,wp,wW,wL,normalizeAtAnchor_entryRat _ _ zRat ar,wa,?_,?_,?_⟩
  · exact wt.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ztr (by norm_num))
  · let m := anchorMarginalValue (Z t) a₀
    have mp : 0<m := by dsimp [m]; linarith
    have mi : m⁻¹≤2 := (inv_le_iff_one_le_mul₀ mp).mpr (by change 1≤2*anchorMarginalValue (Z t) a₀; linarith)
    have mn : 0≤m⁻¹ := inv_nonneg.mpr mp.le
    have hM : (bobMarginal (Z t)).PosSemidef := by
      rw [bobMarginal_eq_marginalL]
      exact LeanSuite.GlueV10.marginalL_psd zp
    have hp0 : Pdiff.PosSemidef := by
      have eh : Pdiffᴴ*Pdiff=Pdiff := by
        rw [(show Pdiffᴴ=Pdiff from actualSubspaceProjector_hermitian _),actualSubspaceProjector_idempotent]
      rw [← eh]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hp := psd_product_trace_re_nonneg _ _ hp0 hM
    change (Pdiff*bobMarginal (normalizeAtAnchor (Z t) a₀)).trace.re≤_
    rw [normalizeAtAnchor,bobMarginal_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    calc
      _ ≤ 2*(Pdiff*bobMarginal (Z t)).trace.re := mul_le_mul_of_nonneg_right mi hp
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hD t ht htε) (by norm_num)
  · intro h
    let m := anchorMarginalValue (Z t) a₀
    have mp : 0<m := by dsimp [m]; linarith
    have mi : m⁻¹≤2 := (inv_le_iff_one_le_mul₀ mp).mpr (by change 1≤2*anchorMarginalValue (Z t) a₀; linarith)
    have mn : 0≤m⁻¹ := inv_nonneg.mpr mp.le
    let O := ordinaryTypeProjector α U h ⊗ₖ ordinaryBobProjector PB h
    change (O*normalizeAtAnchor (Z t) a₀).trace.re≤_
    rw [normalizeAtAnchor,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    calc
      _ ≤ m⁻¹*(G*((t:ℝ)^N/(t:ℝ)^4)) := mul_le_mul_of_nonneg_left (zord h) mn
      _ ≤ 2*(G*((t:ℝ)^N/(t:ℝ)^4)) := mul_le_mul_of_nonneg_right mi (by positivity)
      _ = _ := by ring

#print axioms actual_normalized_quantitative_transition
end
end LeanSuite.PPTSlot
