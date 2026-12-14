import Suite.PPTV15RationalMarkedSummands
import Suite.PPTV15RationalLabelBases
import Suite.PPTV15VariableRationalPPT
import Suite.PPTV15VariableTransitionEstimates
import Suite.PPTV15ChoiPT
import Suite.PPTV15ExactValidSupport
import Suite.PPTV15RationalTransitionClosure
import Suite.PPTV15CompletionOrdinaryDecayClean

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [DecidableEq B] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

/-- The same variable-label rational completion is the actual PPT input
to the trace and near-anchor estimates. Both are proved for one
common family, directly from rational old subspaces and slot cover. -/
theorem actual_quantitative_test_transition_from_cover (a : A→ℚ) (S : Q→Finset R) (J : Q→R→Finset F)
    (U : F→Submodule ℂ (A→ℂ)) (hU : ∀ i, RationalColumnSpan (U i))
    (four : ∀ q, (S q).card=4) (hn : ∀ q r, (J q r).Nonempty)
    (cover : ∀ q r, r∈S q → (fun d => (a d:ℂ))∈⨆ i∈J q r,U i)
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
    (hα : ∀ t, 0<t → t≤δ →
      LeanSuite.GlueV10.form (bobMarginal (X t)) (fun d => (a d:ℂ)) (fun d => (a d:ℂ))=1) :
    ∃ u : Q→R→F→A→ℂ, (∀ q r i, u q r i∈U i) ∧
    ∃ pick : ∀ q q', q≠q' → ChosenSlots S q q',
    ∃ P C0 : Matrix (L×D) (L×D) ℂ,
    let C1 := symmetricPart (assembleC1 (fun d => (a d:ℂ)) S u pick)
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∃ H G : ℝ, 0≤H ∧ 0≤G ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
      let C := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
      C.PosSemidef ∧ ptWord C=C ∧ ptLabel C=C ∧ LabelMatrixSupport J C ∧
        entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/(t:ℝ)^3 ∧
        (∃ A₀ : Matrix (L×D) (L×D) ℚ, cplxRat A₀=C) ∧
        let Z := entryContract C (partyTensorPower fun _ : R => X (t:ℝ))
        Z.PosSemidef ∧ ptWord Z=Z ∧ ptLabel Z=Z ∧ EntryRat Z ∧
        (∀ i j : L×(R→B), (¬validTestLabel S J i.1 ∨ ¬validTestLabel S J j.1) → Z i j=0) ∧
        (∀ p : L, ((ordinaryBobProjector PB p.2)*contractLocal (diagonalLabelBlock C p)
          (partyTensorPower fun _ : R => X (t:ℝ))).trace.re≤G*((t:ℝ)^N/(t:ℝ)^4)) ∧
        Z.trace.re≤(Fintype.card L:ℝ)*(entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)*H/(t:ℝ)^5 ∧
        (∀ q, |(collapseTest Z q q).trace.re-1|≤(Fintype.card L₀:ℝ)*H*(t:ℝ)) ∧
        (∀ q q', q≠q' →
          (collapseTest Z q q+collapseTest Z q' q'-collapseTest Z q q'-collapseTest Z q' q).trace.re ≤
            (2*((Fintype.card L₀:ℝ)*H))*(t:ℝ)) := by
  classical
  let α : A→ℂ := fun d => (a d:ℂ)
  have hu (q : Q) (r : R) : ∃ u : F→A→ℚ, (∀ i, (fun d => (u i d:ℂ))∈U i) ∧
      (∀ i, i∉J q r → u i=0) ∧ (r∈S q → ∑ i,u i=a) := by
    by_cases h : r∈S q
    · obtain ⟨u,hU,hZ,hS⟩ := rational_marked_summands U hU (J q r) a (cover q r h)
      exact ⟨u,hU,hZ,fun _ => hS⟩
    · refine ⟨0,fun i => ?_,fun _ _ => rfl,fun e => (h e).elim⟩
      change (fun _ : A => ((0:ℚ):ℂ))∈U i
      rw [show (fun _ : A => ((0:ℚ):ℂ))=0 from funext (fun _ => by simp)]
      exact (U i).zero_mem
  choose urat urU urZ urS using hu
  let u (q : Q) (r : R) (i : F) (d : A) := (urat q r i d:ℂ)
  have huS (q : Q) (r : R) (hr : r∈S q) : ∑ i,u q r i=α := by
    ext d
    have h := congrArg (fun z : ℚ => (z:ℂ)) (congrFun (urS q r hr) d)
    simpa only [Finset.sum_apply,Rat.cast_sum] using h
  have ar (d : A) : CoeffRat (α d) := ⟨a d,rfl⟩
  obtain ⟨hB,b,hb⟩ := rational_label_and_overlap_choices α ar S J (fun _ _ i => U i) (fun _ _ i => hU i)
  have hz (q : Q) (r : R) (i : F) (h : i∉J q r) : u q r i=0 := by
    ext d
    simp [u,urZ q r i h]
  let U₀ : Q→R→F→Submodule ℂ (A→ℂ) := fun _ _ i => U i
  have hproj (p : L) := rational_span_exact_projector _
    (rational_full_label_space α ar S U₀ (fun _ _ i => hU i) p)
  choose Pr ph pi pf using hproj
  let P₀ := fun p => cplxRat (Pr p)
  have hfix (p : L) (v : D→ℂ) (hv : v∈fullTestSpace α S U₀ p) : P₀ p*ᵥv=v := (pf p v).mp hv
  have hcol (p : L) (d : D) : (fun i => P₀ p i d)∈fullTestSpace α S U₀ p := by
    have e : P₀ p*ᵥPi.single d 1=fun i => P₀ p i d := by
      ext i
      simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    apply (pf p _).mpr
    change P₀ p*ᵥ(fun i => P₀ p i d)=_
    rw [← e,Matrix.mulVec_mulVec,pi p]
  obtain ⟨pick,_⟩ := actual_slot_selection S four
  obtain ⟨refs,hrefs⟩ := actual_references S four
  let b₀ (q : Q) (p p' : L₀) (j : D) (d : D) := (b q p p' j d:ℂ)
  let P := labelProjector (restrictLocalProjectors J P₀)
  let C0 := realGroupedC0 b₀
  let C1 := symmetricPart (assembleC1 α S u pick)
  obtain ⟨M₀,hM,e,he,hComp⟩ := variable_ppt_test_completion α S u U₀ urU four huS J hn hz
    (by intros; simp [α]) (by intros; simp [u]) pick refs hrefs (Classical.choice ‹Nonempty F›)
    b₀ (by intros; simp [b₀]) P₀ ph (fun p => cplxRat_entries_real _) pi hfix hb
  let eps := min (min e δ) 1
  have eps0 : 0<eps := lt_min (lt_min he hδ) (by norm_num)
  have toE {t : ℝ} (hte : t≤eps) : t≤e := hte.trans ((min_le_left _ _).trans (min_le_left _ _))
  have toD {t : ℝ} (hte : t≤eps) : t≤δ := hte.trans ((min_le_left _ _).trans (min_le_right _ _))
  let K := entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0
  have hK : 0≤K := add_nonneg (add_nonneg (entryMass_nonneg _) (entryMass_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (entryMass_nonneg _))
  let m (t : ℝ) := (((M₀:ℝ)/t^3:ℝ):ℂ)
  have hs (q : Q) (p p' : L₀) (i : D) :
      b₀ q p p' i ∈ restrictLabelSpaces J (fullTestSpace α S U₀) (q,p) ⊓
        restrictLabelSpaces J (fullTestSpace α S U₀) (q,p') := by
    rw [← hb]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨H,hH,hBounds⟩ := actual_variable_transition_estimates α S u U₀ urU four huS pick
    (by intros; simp [α]) J hz P₀ ph pi (fun p => cplxRat_entries_real _) hfix hcol b₀ hs m
    X eps T K hT hK (fun t ht hte => hX t ht (toD hte))
      (fun t ht hte => htr t ht (toD hte)) (fun t ht hte => hα t ht (toD hte))
      (fun t ht hte _ => by
        obtain ⟨h1,h2,_,_,h3⟩ := hComp t ht (toE hte)
        exact ⟨h1,h2,h3⟩)
  obtain ⟨G,hG,hGbound⟩ := actual_completion_ordinary_decay_clean α S U u urU J hz pick PA PB hPA hPAi
    hPB hPBi hfixOld P₀ ph pi hfix hcol b₀ hs m X eps C₀ T K hC₀ hT hK N
    (fun t ht hte => hX t ht (toD hte)) (fun t ht hte => hα t ht (toD hte))
    (fun t ht hte => htr t ht (toD hte)) (fun t ht hte => hpair t ht (toD hte))
    (fun t ht hte => by
      obtain ⟨h1,h2,_,_,h3⟩ := hComp t ht (toE hte)
      exact ⟨h1,h2,h3⟩)
  refine ⟨u,urU,pick,P,C0,M₀,hM,eps,eps0,H,G,hH,hG,fun t ht_h t_eps => ?_⟩
  obtain ⟨p0,_,pw,pl,bound⟩ := hComp (t:ℝ) ht_h (toE t_eps)
  have rCt : EntryRat (C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0) := by
    have rP := labelProjector_entryRat
      (restrictLocalProjectors J P₀) (restrictedLocal_entries_rat J P₀ (fun a => cplxRat_entryRat _))
    have rC0 := realGroupedC0_entryRat b₀ (fun q p p' i d => ⟨b q p p' i d,rfl⟩)
    have rC1 := entryRat_symmetricPart (assembleC1_entryRat α S u pick ar (fun q r i d => ⟨urat q r i d,rfl⟩))
    have c3 : CoeffRat (((t:ℝ)^3:ℝ):ℂ) := ⟨t^3,by push_cast; simp⟩
    have cN : CoeffRat (((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ) := ⟨(M₀:ℚ)/t^3,by push_cast; simp⟩
    exact entryRat_add (entryRat_add rC1 (entryRat_smul rP c3)) (entryRat_smul rC0 cN)
  refine ⟨p0,pw,pl,variableCompletion_labelSupport α S u J hz pick P₀ _ b₀ hs _ _,bound,entryRat_exists_matrix _ rCt,?_⟩
  · let W := partyTensorPower (fun _ : R => X (t:ℝ))
    have WPT : ptWord W=W := by
      dsimp [W]
      rw [ptWord_partyTensorPower]
      simp only [hPT (t:ℝ) ht_h (toD t_eps)]
    let Ct := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
    have CtRat : EntryRat Ct := rCt
    obtain ⟨ptL,ptW⟩ := entryContract_both_pt_fixed Ct W pl WPT
    have CtValid := actual_completion_exact_valid_support α S u U₀ urU J hz pick P₀ ph pi hfix hcol b₀ hs
      (((t:ℝ)^3:ℝ):ℂ) (((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)
    exact ⟨entryContract_psd _ _ p0 (partyTensorPower_pos _ (fun r => hX (t:ℝ) ht_h (toD t_eps))),
      ptW,ptL,entryContract_entryRat Ct W CtRat (partyTensorPower_entryRat _ (fun r => hRat t ht_h (toD t_eps))),
      fun i j hh => entryContract_preserves_exact_valid_support S J Ct CtValid W i j hh,
      hGbound (t:ℝ) ht_h t_eps,hBounds (t:ℝ) ht_h t_eps (t_eps.trans (min_le_right _ _))⟩

#print axioms actual_quantitative_test_transition_from_cover
end
end LeanSuite.PPTSlot
