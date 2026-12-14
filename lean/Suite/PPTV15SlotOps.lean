import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false
variable {R B : Type} [Fintype B] [DecidableEq R]
abbrev Tensor (R B : Type) := (R → B) → ℂ

noncomputable def slotAct (r : R) (P : Matrix B B ℂ) (v : Tensor R B) : Tensor R B :=
  fun x => ∑ b, P (x r) b * v (Function.update x r b)

@[simp] theorem slotAct_zero (r : R) (P : Matrix B B ℂ) :
    slotAct r P (0 : Tensor R B) = 0 := by
  funext x; simp [slotAct]

theorem slotAct_comm {r s : R} (h : r ≠ s) (P Q : Matrix B B ℂ) (v : Tensor R B) :
    slotAct s Q (slotAct r P v) = slotAct r P (slotAct s Q v) := by
  classical
  funext x
  simp only [slotAct]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.update_of_ne h,Function.update_of_ne h.symm]
  have e : Function.update (Function.update x s a) r b =
      Function.update (Function.update x r b) s a := by
    funext t
    by_cases h1 : t = r
    · subst t; simp [h]
    · by_cases h2 : t = s
      · subst t; simp [h.symm]
      · simp [Function.update_of_ne,h1,h2]
  rw [e]
  ring

def slice (r : R) (x : R → B) (v : Tensor R B) : B → ℂ :=
  fun b => v (Function.update x r b)

theorem slotAct_slice (r : R) (x : R → B) (A : Matrix B B ℂ)
    (v : Tensor R B) (a : B) :
    slotAct r A v (Function.update x r a) = (A *ᵥ slice r x v) a := by
  simp only [slotAct,Matrix.mulVec,dotProduct,slice,Function.update_self,
    Function.update_idem]

theorem exists_nonzero_slice (r : R) (v : Tensor R B) (hv : v ≠ 0) :
    ∃ x : R → B, slice r x v ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  refine ⟨x,fun h => hx ?_⟩
  have hh := congrFun h (x r)
  simpa [slice,Function.update_eq_self] using hh

theorem active_of_slice (r : R) (x : R → B) (A : Matrix B B ℂ) (v : Tensor R B)
    (h : A *ᵥ slice r x v ≠ 0) : slotAct r A v ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  intro hf
  have hh := congrFun hf (Function.update x r a)
  rw [slotAct_slice] at hh
  exact ha hh

/-- Applying a marked projection does not create a mark on a different slot. -/
theorem slotAct_mark_monotone {r s : R} (h : r ≠ s) (A B' : Matrix B B ℂ)
    (v : Tensor R B) (hc : slotAct s B' (slotAct r A v) ≠ 0) :
    slotAct s B' v ≠ 0 := by
  intro h0
  rw [slotAct_comm h,h0,slotAct_zero] at hc
  exact hc rfl

/-- A nonzero two-slot mark can be pulled backward through any operation
in a third slot. This is the precise property needed to conclude that a
compatible set at the end of the budget process was compatible initially. -/
theorem slotAct_pair_backward {r s t : R} (hr : r ≠ s) (ht : r ≠ t)
    (A B' C : Matrix B B ℂ) (v : Tensor R B)
    (hc : slotAct s B' (slotAct t C (slotAct r A v)) ≠ 0) :
    slotAct s B' (slotAct t C v) ≠ 0 := by
  rw [slotAct_comm ht,slotAct_comm hr] at hc
  intro h
  rw [h,slotAct_zero] at hc
  exact hc rfl

#print axioms slotAct_comm
#print axioms slotAct_pair_backward
end LeanSuite.PPTSlot
