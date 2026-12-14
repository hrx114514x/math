import Suite.PPTV22LinkMarginals
import Suite.PPTV15BistochChoiPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

abbrev ForwardChoi {I : Type} (H : I → Type) := ∀ i j : I, Matrix (H i × H j) (H i × H j) ℂ

def outgoingDeficit (X : ForwardChoi H) (i : Fin (m+2)) : Matrix (H i) (H i) ℂ :=
  1 - ∑ j, (marginalL (X i j))ᵀ

def incomingDeficit (X : ForwardChoi H) (j : Fin (m+2)) : Matrix (H j) (H j) ℂ :=
  1 - ∑ i, marginalR (X i j)

theorem outgoing_trace_fill_identity (X : ForwardChoi H) (i : Fin (m+2)) (M : Matrix (H i) (H i) ℂ) :
    (∑ j, (mapFromChoi (X i j) M).trace)+(outgoingDeficit H X i*M).trace=M.trace := by
  simp only [actual_input_trace_marginal,outgoingDeficit,Matrix.sub_mul,Matrix.one_mul,
    Matrix.sum_mul,Matrix.trace_sub,Matrix.trace_sum]
  abel

theorem incoming_unital_fill_identity (X : ForwardChoi H) (j : Fin (m+2)) :
    (∑ i,mapFromChoi (X i j) 1)+incomingDeficit H X j=1 := by
  simp only [actual_output_marginal,incomingDeficit]
  abel

theorem outTrace_rows (X : ForwardChoi H) (g : ℚ)
    (ht : ∀ i j, (X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0) (i : Fin (m+2)) :
    (outgoingDeficit H X i).trace=if i=Fin.last (m+1) then (Fintype.card (H i):ℂ)
      else (Fintype.card (H i):ℂ)-(g:ℂ) := by
  simp only [outgoingDeficit,Matrix.trace_sub,Matrix.trace_one,Matrix.trace_sum,
    Matrix.trace_transpose,link_input_marginal_trace,ht]
  by_cases e : i=Fin.last (m+1)
  · subst i
    have nope (j : Fin (m+2)) : j.val ≠ m+1+1 := by
      have z := j.isLt
      exact ne_of_lt z
    simp [nope]
  · have h : i.val+1<m+2 := by
      have z := i.isLt
      have et : i.val ≠ m+1 := fun h => e (Fin.ext h)
      omega
    let j : Fin (m+2) := ⟨i.val+1,h⟩
    rw [if_neg e,Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      have ne : k.val≠i.val+1 := fun he => hk (Fin.ext he)
      simp [ne]
    · simp

theorem inTrace_cols (X : ForwardChoi H) (g : ℚ)
    (ht : ∀ i j, (X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0) (j : Fin (m+2)) :
    (incomingDeficit H X j).trace=if j=0 then (Fintype.card (H j):ℂ)
      else (Fintype.card (H j):ℂ)-(g:ℂ) := by
  simp only [incomingDeficit,Matrix.trace_sub,Matrix.trace_one,Matrix.trace_sum,
    link_output_marginal_trace,ht]
  by_cases e : j=0
  · subst j
    simp
  · have hn : j.val≠0 := fun h => e (Fin.ext h)
    let i : Fin (m+2) := ⟨j.val-1,by have z := j.isLt; omega⟩
    rw [if_neg e,Finset.sum_eq_single i]
    · have hv : j.val=i.val+1 := by dsimp [i]; omega
      simp [hv]
    · intro k _ hk
      have ne : j.val≠k.val+1 := fun he => hk (Fin.ext (by dsimp [i]; omega))
      simp [ne]
    · simp

#print axioms outgoing_trace_fill_identity
#print axioms inTrace_cols
end
end LeanSuite.PPTSlot
