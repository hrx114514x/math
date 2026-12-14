import Suite.PPTV24QuantCrossGram
import Suite.PPTV15TotalTrace
import Suite.PPTV24ProbeTraceDual
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {L D Y T : Type} [Fintype L] [Fintype D] [Fintype Y] [Fintype T] [DecidableEq D]
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "X" => Matrix (D×Y) (D×Y) ℂ

theorem quant_entryContract_rankOne_trace (v : L×D→ℂ) (x : X)
    (rv : ∀ p,(v p).im=0) :
    (entryContract (pairOuter v v) x).trace.re =
      ∑ l, (form (bobMarginal x) (fun i=>v (l,i)) (fun i=>v (l,i))).re := by
  rw [trace_entryContract_by_label]
  apply Finset.sum_congr rfl
  intro l _
  rw [trace_contractLocal]
  have e : (diagonalLabelBlock (pairOuter v v) l)ᵀ=pairOuter (fun i=>v (l,i)) (fun i=>v (l,i)) := by
    ext i j
    have st (p : L×D) : star (v p)=v p := Complex.conj_eq_iff_im.mpr (rv p)
    simp only [Matrix.transpose_apply,diagonalLabelBlock,Matrix.submatrix_apply,pairOuter, st]
    exact mul_comm _ _
  rw [e,Matrix.trace_mul_comm,probe_trace_outer]

theorem quant_entryContract_sum_left (C : T→M) (x : X) :
    entryContract (∑ i,C i) x = ∑ i,entryContract (C i) x := by
  ext a b
  simp only [entryContract,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
  let F (i : T) (p q : D) := C i (a.1,p) (b.1,q)*x (p,a.2) (q,b.2)
  change (∑ p,∑ q,∑ i,F i p q)=∑ i,∑ p,∑ q,F i p q
  have e (p : D) : (∑ q,∑ i,F i p q)=∑ i,∑ q,F i p q := Finset.sum_comm
  simp_rw [e]
  exact Finset.sum_comm

theorem quant_entryContract_listGram_trace (v : T→L×D→ℂ) (x : X)
    (rv : ∀ t p,(v t p).im=0) :
    (entryContract (quantListGram v) x).trace.re =
      ∑ t,∑ l,(form (bobMarginal x) (fun i=>v t (l,i)) (fun i=>v t (l,i))).re := by
  unfold quantListGram
  rw [quant_entryContract_sum_left,Matrix.trace_sum,Complex.re_sum]
  simp only [quant_entryContract_rankOne_trace _ _ (rv _)]

#print axioms quant_entryContract_listGram_trace
end
end LeanSuite.PPTSlot
