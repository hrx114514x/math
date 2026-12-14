import Suite.PPTV22FilledBlocks
import Suite.PPTV22TraceDominates
import Suite.PPTV15RationalChain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem psd_1_sub_of_trace {A : Type} [Fintype A] [DecidableEq A] (X : Matrix A A ℂ)
    (p : X.PosSemidef) (g : ℚ) (e : X.trace=(g:ℂ)) (h : (g:ℝ)≤1) :
    (1-X).PosSemidef := by
  have t := psd_trace_ceiling X p
  rw [e] at t
  have s := LeanSuite.GlueV10.real_smul_psd (1-(g:ℝ)) (sub_nonneg.mpr h)
    (Matrix.PosSemidef.one : (1:Matrix A A ℂ).PosSemidef)
  have r := s.add t
  convert r using 1
  ext i j
  simp [sub_mul,one_mul]

theorem source_deficits_psd_real (X : ForwardChoi H) (g : ℚ)
    (hg : (g:ℝ)≤1)
    (links : ∀ i j, RationalPPTLink (X i j))
    (ht : ∀ i j, (X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0)
    (hz : ∀ i j : Fin (m+2), j.val≠i.val+1 → X i j=0) :
    (∀ i, (outgoingDeficit H X i).PosSemidef ∧
      (outgoingDeficit H X i)ᵀ=outgoingDeficit H X i) ∧
    (∀ i, (incomingDeficit H X i).PosSemidef ∧
      (incomingDeficit H X i)ᵀ=incomingDeficit H X i) := by
  have zL (i j : Fin (m+2)) (hh : j.val≠i.val+1) : marginalL (X i j)=0 := by
    rw [hz i j hh]; ext p q; simp [marginalL]
  have zR (i j : Fin (m+2)) (hh : j.val≠i.val+1) : marginalR (X i j)=0 := by
    rw [hz i j hh]; ext p q; simp [marginalR]
  constructor
  · intro i
    unfold outgoingDeficit
    by_cases h : i.val+1<m+2
    · let j : Fin (m+2) := ⟨i.val+1,h⟩
      have hj : j.val=i.val+1 := rfl
      rw [Finset.sum_eq_single j]
      · have sm := (real_link_marginals_symmetric _ (links i j).2.2.1 (links i j).2.1).1
        rw [sm]
        refine ⟨psd_1_sub_of_trace _ (LeanSuite.GlueV10.marginalL_psd (links i j).1) g ?_ hg,?_⟩
        · rw [link_input_marginal_trace,ht,if_pos hj]
        · rw [Matrix.transpose_sub,Matrix.transpose_one,sm]
      · intro k _ hk
        have ne : k.val≠i.val+1 := fun he => hk (Fin.ext he)
        rw [zL i k ne,Matrix.transpose_zero]
      · simp
    · have eqz : (∑ j, (marginalL (X i j))ᵀ)=0 := by
        apply Finset.sum_eq_zero
        intro j _
        have ne : j.val≠i.val+1 := fun he => h (he ▸ j.isLt)
        rw [zL i j ne,Matrix.transpose_zero]
      simp [eqz,Matrix.PosSemidef.one]
  · intro j
    unfold incomingDeficit
    by_cases h : j.val=0
    · have eqz : (∑ i, marginalR (X i j))=0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply zR
        omega
      simp [eqz,Matrix.PosSemidef.one]
    · let i : Fin (m+2) := ⟨j.val-1,by have z := j.isLt; omega⟩
      have hi : j.val=i.val+1 := by dsimp [i]; omega
      rw [Finset.sum_eq_single i]
      · have sm := (real_link_marginals_symmetric _ (links i j).2.2.1 (links i j).2.1).2
        refine ⟨psd_1_sub_of_trace _ (LeanSuite.GlueV10.marginalR_psd (links i j).1) g ?_ hg,?_⟩
        · rw [link_output_marginal_trace,ht,if_pos hi]
        · rw [Matrix.transpose_sub,Matrix.transpose_one,sm]
      · intro k _ hk
        exact zR k j (fun he => hk (Fin.ext (by dsimp [i]; omega)))
      · simp

#print axioms source_deficits_psd_real
end
end LeanSuite.PPTSlot
