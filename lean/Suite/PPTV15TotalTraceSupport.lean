import Suite.PPTV15TotalTrace
import Suite.PPTV15TruePPTCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D : Type} [Fintype L] [Fintype D] [DecidableEq L] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "W" => Matrix (L×D) (L×D) ℂ

theorem entryMass_diagonalBlock (C : W) (a : L) :
    entryMass (diagonalLabelBlock C a) ≤ entryMass C := by
  unfold entryMass
  simp only [Fintype.sum_prod_type,diagonalLabelBlock,Matrix.submatrix_apply]
  apply le_trans _ (Finset.single_le_sum
    (f := fun p => ∑ i : D, ∑ q : L, ∑ j : D, ‖C (p,i) (q,j)‖)
    (fun p _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
    (Finset.mem_univ a))
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun q => ∑ j : D, ‖C (a,i) (q,j)‖)
    (fun q _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ a)

theorem block_hermitian (C : W) (hC : C.IsHermitian) (p : L) :
    (diagonalLabelBlock C p).IsHermitian :=
  hC.submatrix _

theorem block_transpose_real (C : W) (hC : C.IsHermitian) (rC : EntryReal C) (p : L) :
    (diagonalLabelBlock C p)ᵀ=diagonalLabelBlock C p := by
  ext i j
  have e := congrFun (congrFun (show Cᴴ=C from hC) (p,i)) (p,j)
  simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,diagonalLabelBlock,Matrix.submatrix_apply,
    rC (p,j) (p,i)] using e

theorem label_projector_slice (P : L→M) (p : L) :
    labelProjector P * LeanSuite.GlueV10.coordinateSlice (fun i : D => (p,i)) =
      LeanSuite.GlueV10.coordinateSlice (fun i : D => (p,i)) * P p := by
  ext ⟨q,i⟩ j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,labelProjector,Matrix.of_apply,
    LeanSuite.GlueV10.coordinateSlice,Matrix.submatrix_apply,id_eq,Matrix.one_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : q=p
    · subst q
      simp only [if_true,Prod.mk.injEq,true_and]
      rw [Finset.sum_eq_single j,Finset.sum_eq_single i]
      · simp
      · intro j' _ hj; simp [Ne.symm hj]
      · simp
      · intro i' _ hi; simp [hi]
      · simp
    · simp [h]
  · intro q' _ h
    simp [h]
  · simp

theorem support_diagonal_from_global (C : W) (P : L→M)
    (hP : ∀ p, (P p).IsHermitian) (hs : labelProjector P*C*labelProjector P=C) (p : L) :
    P p*diagonalLabelBlock C p*P p=diagonalLabelBlock C p := by
  let E := LeanSuite.GlueV10.coordinateSlice (fun i : D => (p,i))
  have he : labelProjector P*E=E*P p := label_projector_slice P p
  have he' := congrArg Matrix.conjTranspose he
  simp only [Matrix.conjTranspose_mul,(show (labelProjector P)ᴴ=labelProjector P from labelProjector_hermitian P hP),
    (show (P p)ᴴ=P p from hP p)] at he'
  have ht : Eᴴ*C*E = diagonalLabelBlock C p := LeanSuite.GlueV10.coordinateSlice_compress _ _
  rw [← ht]
  calc
    _ = (P p*Eᴴ)*C*(E*P p) := by simp only [Matrix.mul_assoc]
    _ = Eᴴ*(labelProjector P*C*labelProjector P)*E := by
      rw [← he',← he]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hs]

#print axioms support_diagonal_from_global
#print axioms entryMass_diagonalBlock
end
end LeanSuite.PPTSlot
