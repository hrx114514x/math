import Suite.PPTV15RestoredFullTrace
import Suite.PPTV15AnchorLineTrace
import Suite.PPTV15CompressedFamilyPair
import Suite.PPTV15ChainNormalize
import Suite.PPTV15ComplexProjector

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F
local notation "form" => LeanSuite.GlueV10.form

noncomputable local instance restoredCompressionTestDec (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ)) :
    DecidableEq (AllTests (R:=R) α U) := Classical.decEq _

theorem tensorProductMatrix_ones {R B : Type} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq B] :
    tensorProductMatrix (fun _ : R => (1:Matrix B B ℂ))=1 := by
  classical
  ext i j
  by_cases eq : i=j
  · subst j; simp [tensorProductMatrix,Matrix.one_apply]
  · obtain ⟨r,hr⟩ : ∃ r,i r≠j r := by
      by_contra! h
      exact eq (funext h)
    simp only [tensorProductMatrix,Matrix.of_apply,Matrix.one_apply,if_neg eq]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Complete restoration and compression on the actual normalized
test-space Choi family. Both the compression dimension and its
rational basis are chosen once, independently of the parameter. -/
theorem actual_restored_compression_step (PB : F→Matrix B B ℂ)
    (hPB : ∀ i,(PB i).IsHermitian) (hPBi : ∀ i,PB i*PB i=PB i)
    (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ)) (q₀ : AllTests (R:=R) α U)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : PB i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F))
    (k m : ℕ)
    (X : ℚ→Matrix ((AllTests (R:=R) α U×H)×(R→B))
      ((AllTests (R:=R) α U×H)×(R→B)) ℂ)
    (ε C K G : ℝ) (hε : 0<ε) (hC : 0≤C) (hK : 0≤K) (hG : 0≤G)
    (hX : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → RationalPPTChain m (AllTests (R:=R) α U×H) (R→B) (X t))
    (hα : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
      form (bobMarginal (X t)) (ordinaryAnchor α U q₀) (ordinaryAnchor α U q₀)=1)
    (htr : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → (X t).trace.re≤C/(t:ℝ)^5)
    (hD : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
      ((actualSubspaceProjector (diffSpace (ordinaryAnchor α U q₀) (ordinaryAnchor α U)))*
        bobMarginal (X t)).trace.re≤K*(t:ℝ))
    (hPair : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → ∀ h : H,
      ((ordinaryTypeProjector α U h ⊗ₖ ordinaryBobProjector PB h)*X t).trace.re
        ≤G*((t:ℝ)^(k+4)/(t:ℝ)^4)) :
    let L := AllTests (R:=R) α U×H
    let D := Fin k→L
    let Y := Fin k→R→B
    let I := Option (Fin k×H)
    ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ, ∃ a : Fin n→ℚ,
      ∃ V : I→Submodule ℂ (Fin n→ℂ), ∃ PA : I→Matrix (Fin n) (Fin n) ℂ,
      (∀ i,RationalColumnSpan (V i)) ∧
      (∀ i,(PA i).IsHermitian ∧ PA i*PA i=PA i ∧ ∀ v,PA i*ᵥv=v ↔ v∈V i) ∧
      (∀ y : Y→ℂ,y≠0 → (fun j => (a j:ℂ))∈⨆ i,⨆ (_ : restoredPairBob PB k i*ᵥy≠0),V i) ∧
      ∃ δ C' K' : ℝ, 0<δ ∧ 0≤C' ∧ 0≤K' ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤δ →
        let W := firstCompression (cplxRatBasis E) (partyTensorPower fun _ : Fin k => X t)
        RationalPPTChain m (Fin n) Y W ∧
        form (bobMarginal W) (fun j => (a j:ℂ)) (fun j => (a j:ℂ))=1 ∧
        W.trace.re≤C'/(t:ℝ)^5 ∧
        ∀ i, ((PA i ⊗ₖ restoredPairBob PB k i)*W).trace.re≤K'*(t:ℝ)^k := by
  classical
  dsimp only
  let L := AllTests (R:=R) α U×H
  let D := Fin k→L
  let Y := Fin k→R→B
  let I := Option (Fin k×H)
  let a₀ := ordinaryAnchor α U q₀
  let D₀ := diffSpace a₀ (ordinaryAnchor α U)
  let A₀ := Submodule.span ℂ ({a₀}:Set (L→ℂ))
  let Pd := actualSubspaceProjector D₀
  have dh := actualSubspaceProjector_hermitian D₀
  have di := actualSubspaceProjector_idempotent D₀
  have df := actualSubspaceProjector_fixes_iff D₀
  obtain ⟨P₀,lh,li,lf⟩ := rational_span_exact_projector A₀ (rationalColumnSpan_line a₀ (ordinaryAnchor_coeffRat α U q₀))
  let Pl := cplxRat P₀
  let Pu := ordinaryTypeProjector (R:=R) α U
  have uh := ordinaryTypeProjector_hermitian (R:=R) α U
  have ui := ordinaryTypeProjector_idempotent (R:=R) α U
  have uf := ordinaryTypeProjector_fixes_iff (R:=R) α U
  have dps := projector_psd_of_hermitian_idempotent Pd dh di
  have lps := projector_psd_of_hermitian_idempotent Pl lh li
  have ups (h : H) := projector_psd_of_hermitian_idempotent (Pu h) (uh h) (ui h)
  obtain ⟨M,hM,lb⟩ := anchor_line_trace_uniform (B:=R→B) a₀ Pl lh li (fun v => (lf v).mpr)
  obtain ⟨n,E,_,he,a,ha,hV,hcover⟩ := actual_restored_compression_geometry PB α U q₀ cover count k
  let Z := cplxRatBasis E
  let V (p : I) := (restoredPairFirst α U q₀ k p).comap Z.mulVecLin
  have proj (p : I) := rational_span_exact_projector (V p) (hV p)
  choose Q qh qi qf using proj
  let PA := fun p => cplxRat (Q p)
  let Wp := restoredBasisSpaces D₀ A₀ (ordinaryFirst α U) k
  let Pp := restoredBasisProj Pd Pl Pu k
  have facts (p : Option I) := restoredBasisProj_facts D₀ A₀ (ordinaryFirst α U) Pd Pl Pu dh di lh li uh ui
    df (fun v => (lf v).symm) uf k p
  have pEq (p : I) : Wp (some p)=restoredPairFirst α U q₀ k p := by
    cases p <;> rfl
  have spanLe : restoredCompressionSpace α U q₀ k≤⨆ i,Wp i := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro v ⟨rfl⟩
      have ea : pureTensor (fun _ : Fin k => a₀)∈Wp none := by
        apply Submodule.subset_span
        exact ⟨fun _ => a₀,fun _ => Submodule.subset_span (Set.mem_singleton _),rfl⟩
      exact Submodule.mem_iSup_of_mem none ea
    · apply iSup_le
      intro p z hz
      exact Submodule.mem_iSup_of_mem (some p) (by rwa [pEq])
  have col (j : Fin n) : (fun d => Z d j)∈⨆ p,Wp p := by
    apply spanLe
    exact (he _).mpr ⟨Pi.single j 1,Matrix.mulVec_single_one _ _⟩
  obtain ⟨r,hr,traceBound⟩ := combined_span_compression_trace Wp Pp (fun i => (facts i).1)
    (fun i => (facts i).2.1) (fun i v => ((facts i).2.2 v).mpr) Z col
  have bps (p : I) : (restoredPairBob PB k p).PosSemidef :=
    let hp := restoredPairBob_hermitian_idempotent PB hPB hPBi k p
    projector_psd_of_hermitian_idempotent _ hp.1 hp.2
  obtain ⟨s,hs,pairBound⟩ := compressed_family_pair_bound Z (restoredPairFirst α U q₀ k)
    (fun p => Pp (some p)) PA (restoredPairBob PB k) (fun p => (facts (some p)).1)
    (fun p => (facts (some p)).2.1) qh qi
    (fun p v hv => ((facts (some p)).2.2 v).mpr (show v∈Wp (some p) from (pEq p).symm ▸ hv))
    (fun p v hv => (qf p v).mpr hv) bps
  let δ := min ε 1
  let b₀ := K^k+M^k+(max K M)^(k-1)*C
  let b₁ := K^k+(max K M)^(k-1)*G
  have b00 : 0≤b₀ := by dsimp [b₀]; positivity
  have b10 : 0≤b₁ := by dsimp [b₁]; positivity
  refine ⟨n,E,a,V,PA,hV,fun i => ⟨qh i,qi i,fun v => (qf i v).symm⟩,hcover,δ,r*b₀,s*b₁,
    lt_min hε (by norm_num),mul_nonneg hr b00,mul_nonneg hs b10,fun t ht hte => ?_⟩
  have htε := hte.trans (min_le_left _ _)
  have ht1 := hte.trans (min_le_right _ _)
  let XX := partyTensorPower (fun _ : Fin k => X t)
  let W := firstCompression Z XX
  have old := hX t ht htε
  have xx := rational_ppt_chain_tensor (R:=Fin k) _ old
  have xp := (rational_ppt_chain_link _ xx).1
  have op := (rational_ppt_chain_link _ old).1
  have marg : (bobMarginal XX).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd xp
  have c0 (i : D) (j : Fin n) : CoeffRat (Z i j) := ⟨E i j,rfl⟩
  refine ⟨rational_ppt_chain_compression XX xx Z c0,?_,?_,?_⟩
  · change form (bobMarginal W) _ _=1
    rw [firstCompression_bobMarginal,LeanSuite.GlueV10.pullback_form,ha]
    change form (bobMarginal XX) (tensorProductVec (fun _ : Fin k => a₀))
      (tensorProductVec (fun _ : Fin k => a₀))=1
    rw [partyTensor_marginal_form]
    rw [show form (bobMarginal (X t)) a₀ a₀=1 from hα t ht htε]
    simp
  · change W.trace.re≤_
    rw [← bobMarginal_trace W,firstCompression_bobMarginal]
    have z := traceBound (bobMarginal XX) (b₀/(t:ℝ)^5) marg (by positivity)
      (fun i => restored_basis_trace_uniform Pd Pl Pu dps lps ups uh ui k (t:ℝ) K M C ht ht1
        hK hM hC (X t) op (hD t ht htε) (lb _ op (hα t ht htε)) (htr t ht htε) i)
    exact z.trans_eq (by ring)
  · have pold (i : I) : (((Pp (some i) ⊗ₖ restoredPairBob PB k i)*XX).trace).re≤b₁*(t:ℝ)^k := by
      cases i with
      | none =>
        have h := actual_restored_terminal_pair k Pd (X t) (t:ℝ) K dps op (hD t ht htε)
        rw [tensorProductMatrix_ones,mul_pow] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [b₁]; linarith [show 0≤(max K M)^(k-1)*G by positivity]) (by positivity))
      | some i =>
        have hv := ordinaryBobProjector_hermitian_idempotent PB hPB hPBi i.2
        have z := actual_restored_ordinary_pair Pd Pl (Pu i.2) (ordinaryBobProjector PB i.2) i.1
          (X t) (t:ℝ) K M G (k+4) dps lps (ups i.2) (projector_psd_of_hermitian_idempotent _ hv.1 hv.2)
          op ht ht1 hK hM hG (hD t ht htε) (lb _ op (hα t ht htε)) (hPair t ht htε i.2)
        have f : (t:ℝ)^(k+4)/(t:ℝ)^4=(t:ℝ)^k := by rw [pow_add,mul_div_cancel_right₀ _ (ne_of_gt (pow_pos ht 4))]
        rw [f] at z
        exact z.trans (by dsimp [b₁]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [show 0≤K^k by positivity]) (by positivity))
    intro i
    exact (pairBound XX (b₁*(t:ℝ)^k) xp (by positivity) pold i).trans_eq (by ring)

#print axioms actual_restored_compression_step
end
end LeanSuite.PPTSlot
