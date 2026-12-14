import Suite.PPTV15CompressionPT
import Suite.PPTV15RationalTransitionClosure
import Suite.PPTV15PairedContraction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {D A B : Type} [Fintype D] [Fintype A] [Fintype B]
variable [DecidableEq D] [DecidableEq A] [DecidableEq B]

theorem firstCompression_entryRat (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ)
    (hP : ∀ i j, CoeffRat (P i j)) (hX : EntryRat X) : EntryRat (firstCompression P X) := by
  intro i j
  rw [firstCompression_expansion]
  exact coeffRat_finset_sum Finset.univ _ (fun d _ => coeffRat_finset_sum Finset.univ _
    (fun e _ => coeffRat_mul (coeffRat_mul (coeffRat_star (hP d i.1)) (hP e j.1)) (hX _ _)))

theorem firstCompression_bobMarginal (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) :
    bobMarginal (firstCompression P X)=Pᴴ*bobMarginal X*P := by
  ext i j
  simp only [bobMarginal,Matrix.of_apply,firstCompression_expansion,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem firstCompression_pair_trace (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    (((U ⊗ₖ V)*firstCompression P X).trace) =
      ((((P*U*Pᴴ) ⊗ₖ V)*X).trace) := by
  unfold firstCompression
  have e : (P ⊗ₖ (1:Matrix B B ℂ))*(U ⊗ₖ V)*(P ⊗ₖ (1:Matrix B B ℂ))ᴴ =
      ((P*U*Pᴴ) ⊗ₖ V) := by
    have he : (P ⊗ₖ (1:Matrix B B ℂ))ᴴ=Pᴴ ⊗ₖ (1:Matrix B B ℂ)ᴴ := by
      ext i j
      by_cases h : i.2=j.2 <;> simp [Matrix.conjTranspose_apply,Matrix.kronecker_apply,star_mul',mul_comm,Matrix.one_apply,h,Ne.symm]
    rw [he,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  rw [← e]
  let E := P ⊗ₖ (1:Matrix B B ℂ)
  change ((U ⊗ₖ V)*(Eᴴ*X*E)).trace=(E*(U ⊗ₖ V)*Eᴴ*X).trace
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Fixed-factor transfer for product subspaces in the actual
non-isometric compression. No orthonormality of the rational
basis columns is required. -/
theorem firstCompression_pair_bound (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (W : Matrix D D ℂ)
    (hU : U.IsHermitian) (hV : V.PosSemidef) (hW : W.IsHermitian) (hWi : W*W=W)
    (hFix : W*(P*U)=P*U) (hX : X.PosSemidef) :
    (((U ⊗ₖ V)*firstCompression P X).trace).re ≤
      entryMass (P*U*Pᴴ)*(((W ⊗ₖ V)*X).trace).re := by
  rw [firstCompression_pair_trace]
  let Q := P*U*Pᴴ
  have qh : Q.IsHermitian := by
    change Qᴴ=Q
    simp [Q,Matrix.conjTranspose_mul,(show Uᴴ=U from hU),Matrix.mul_assoc]
  have h1 : W*Q=Q := by
    dsimp [Q]
    rw [← Matrix.mul_assoc,hFix]
  have h2 : Q*W=Q := by
    have e := congrArg Matrix.conjTranspose h1
    simpa only [Matrix.conjTranspose_mul,(show Qᴴ=Q from qh),(show Wᴴ=W from hW)] using e
  have ps := real_smul_proj_dominates W Q hW hWi qh (by rw [h1,h2]) (entryMass Q) le_rfl
  have hp := kronecker_psd_explicit _ V ps hV
  have hD : ((((entryMass Q:ℝ):ℂ)•W-Q) ⊗ₖ V) =
      (((entryMass Q:ℝ):ℂ)•(W ⊗ₖ V))-(Q ⊗ₖ V) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.kronecker_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [hD] at hp
  have hn := psd_product_trace_re_nonneg _ _ hp hX
  rw [Matrix.sub_mul,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hn
  change (((Q ⊗ₖ V)*X).trace).re≤entryMass Q*(((W ⊗ₖ V)*X).trace).re
  linarith

#print axioms firstCompression_entryRat
#print axioms firstCompression_bobMarginal
#print axioms firstCompression_pair_bound
end
end LeanSuite.PPTSlot
