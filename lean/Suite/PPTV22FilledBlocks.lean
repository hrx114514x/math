import Suite.PPTV22DirectedDeficits
import Suite.PPTV22PrepareSeparable
import Suite.PPTV15RationalChain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem choi_add_linear {A B : Type} [DecidableEq A]
    (F G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) :
    PPTChoi.choi (F+G)=PPTChoi.choi F+PPTChoi.choi G := by
  ext p q; rfl

theorem choi_smul_linear {A B : Type} [DecidableEq A]
    (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (c : ℂ) :
    PPTChoi.choi (c•F)=c•PPTChoi.choi F := by
  ext p q; rfl

def directedCompletion (X : ForwardChoi H) (g : ℚ) :
    ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ :=
  fun i j => mapFromChoi (X i j)+fillTransitionMap H (outgoingDeficit H X) (incomingDeficit H X)
    (fun a b => (sourceDeficitMass (m+1) (fun i => Fintype.card (H i)) (g:ℝ) a b:ℂ)) i j

theorem directedCompletion_bistochastic (X : ForwardChoi H) (g : ℚ)
    (hg : (g:ℝ)<1) (hd : ∀ i, 0<Fintype.card (H i))
    (ht : ∀ i j, (X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0) :
    let G := assembledBlockLinearMap H (directedCompletion H X g)
    G 1=1 ∧ ∀ Z, (G Z).trace=Z.trace := by
  let D := outgoingDeficit H X
  let E := incomingDeficit H X
  let s : Fin (m+2)→Fin (m+2)→ℂ := fun i j =>
    (sourceDeficitMass (m+1) (fun i => Fintype.card (H i)) (g:ℝ) i j:ℂ)
  have nd (i) : (D i).trace≠0 := by
    dsimp [D]
    rw [outTrace_rows H X g ht]
    have pos : 0<(Fintype.card (H i):ℝ)-(g:ℝ) := by
      have h1 : 1≤(Fintype.card (H i):ℝ) := by exact_mod_cast hd i
      linarith
    split_ifs
    · exact_mod_cast (hd i).ne'
    · exact fun e => pos.ne' (by simpa using congrArg Complex.re e)
  have ne (j) : (E j).trace≠0 := by
    dsimp [E]
    rw [inTrace_cols H X g ht]
    have pos : 0<(Fintype.card (H j):ℝ)-(g:ℝ) := by
      have h1 : 1≤(Fintype.card (H j):ℝ) := by exact_mod_cast hd j
      linarith
    split_ifs
    · exact_mod_cast (hd j).ne'
    · exact fun e => pos.ne' (by simpa using congrArg Complex.re e)
  have rows : ∀ i, ∑ j,s i j=(D i).trace := by
    intro i
    dsimp [s,D]
    rw [← Complex.ofReal_sum,sourceDeficit_rows,outTrace_rows H X g ht]
    split_ifs <;> push_cast <;> simp
  have cols : ∀ j, ∑ i,s i j=(E j).trace := by
    intro j
    dsimp [s,E]
    rw [← Complex.ofReal_sum,sourceDeficit_columns,inTrace_cols H X g ht]
    split_ifs <;> push_cast <;> simp
  exact bistoch_completion_checked H (fun i j => mapFromChoi (X i j)) D E s nd ne rows cols
    (outgoing_trace_fill_identity H X) (incoming_unital_fill_identity H X)

#print axioms directedCompletion_bistochastic
end
end LeanSuite.PPTSlot
