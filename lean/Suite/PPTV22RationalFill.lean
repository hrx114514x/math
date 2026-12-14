import Suite.PPTV22FillCertificate
import Suite.PPTV15RationalTransitionClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem coeffRat_div_actual {z w : ℂ} (hz : CoeffRat z) (hw : CoeffRat w) : CoeffRat (z/w) := by
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨b,rfl⟩ := hw
  exact ⟨a/b,by simp⟩

theorem trace_preserves_entryRat {K : Type} [Fintype K] (X : Matrix K K ℂ)
    (h : EntryRat X) : CoeffRat X.trace :=
  coeffRat_finset_sum Finset.univ _ (fun a _ => h a a)

theorem outgoingDeficit_rational {m : ℕ} (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)] (X : ForwardChoi H)
    (hr : ∀ i j, EntryRat (X i j)) (i : Fin (m+2)) :
    EntryRat (outgoingDeficit H X i) := by
  intro k l
  simp only [outgoingDeficit,Matrix.sub_apply,Matrix.one_apply,Matrix.sum_apply,Matrix.transpose_apply,
    LeanSuite.GlueV10.marginalL]
  apply coeffRat_sub
  · split <;> first | exact coeffRat_one | exact coeffRat_zero
  · exact coeffRat_finset_sum Finset.univ _ (fun j _ =>
      coeffRat_finset_sum Finset.univ _ (fun b _ => hr i j _ _))

theorem incomingDeficit_rational {m : ℕ} (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)] (X : ForwardChoi H)
    (hr : ∀ i j, EntryRat (X i j)) (j : Fin (m+2)) :
    EntryRat (incomingDeficit H X j) := by
  intro k l
  simp only [incomingDeficit,Matrix.sub_apply,Matrix.one_apply,Matrix.sum_apply,
    LeanSuite.GlueV10.marginalR]
  apply coeffRat_sub
  · split <;> first | exact coeffRat_one | exact coeffRat_zero
  · exact coeffRat_finset_sum Finset.univ _ (fun i _ =>
      coeffRat_finset_sum Finset.univ _ (fun b _ => hr i j _ _))

theorem rational_filledDirected_link {m : ℕ} (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)] (X : ForwardChoi H)
    (hr : ∀ i j, EntryRat (X i j)) (g : ℚ) (i j : Fin (m+2)) :
    EntryRat (PPTChoi.choi (directedCompletion H X g i j)) := by
  unfold directedCompletion fillTransitionMap
  rw [choi_add_linear,choi_mapFromChoi,choi_smul_linear,prepareMap_choi]
  let D := outgoingDeficit H X i
  let E := incomingDeficit H X j
  let s := (sourceDeficitMass (m+1) (fun i => Fintype.card (H i)) (g:ℝ) i j:ℂ)
  have hD := outgoingDeficit_rational H X hr i
  have hE := incomingDeficit_rational H X hr j
  have hs : CoeffRat s := by
    dsimp [s,sourceDeficitMass]
    split_ifs <;> push_cast
    · exact coeffRat_add (coeffRat_sub ⟨Fintype.card (H i),by simp⟩ ⟨g,rfl⟩) ⟨g,rfl⟩
    · simpa using coeffRat_sub ⟨(Fintype.card (H i):ℚ),by simp⟩ (⟨g,rfl⟩ : CoeffRat (g:ℂ))
    · rw [zero_add]
      exact ⟨g,rfl⟩
    · simpa using coeffRat_zero
  intro p q
  change CoeffRat ((X i j+(s/(D.trace*E.trace)) • (Dᵀ ⊗ₖ E)) p q)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  exact coeffRat_add (hr i j p q) (coeffRat_mul (coeffRat_div_actual hs
    (coeffRat_mul (trace_preserves_entryRat D hD) (trace_preserves_entryRat E hE)))
    (coeffRat_mul (hD q.1 p.1) (hE p.2 q.2)))

theorem assembled_directedChoirat {I : Type} [Fintype I] [DecidableEq I] (H : I→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)] (G : ∀ i j,
      Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (hr : ∀ i j, EntryRat (PPTChoi.choi (G i j))) :
    EntryRat (PPTChoi.choi (assembledBlockLinearMap H G)) := by
  intro p q
  by_cases h : p.1.1=q.1.1 ∧ p.2.1=q.2.1
  · rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
    rcases q with ⟨⟨i',a'⟩,⟨j',b'⟩⟩
    obtain ⟨rfl,rfl⟩ := h
    change CoeffRat (PPTChoi.choi (assembledBlockLinearMap H G)
      (pairBlockEmbed H i j (a,b)) (pairBlockEmbed H i j (a',b')))
    rw [assembled_choi_inside]
    exact hr i j _ _
  · rw [assembled_choi_outside H G p q (not_and_or.mp h)]
    exact coeffRat_zero

#print axioms rational_filledDirected_link
#print axioms assembled_directedChoirat
end
end LeanSuite.PPTSlot
