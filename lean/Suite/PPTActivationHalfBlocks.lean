import Suite.PPTActivationHalfTraceObstruction
namespace PPTActivationHalf
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

theorem sumBlockTrace (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (Matrix.fromBlocks (-X) 0 0 Y).trace.re = Y.trace.re-X.trace.re := by
  unfold Matrix.trace
  simp only [Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Finset.sum_neg_distrib,Complex.add_re,Complex.neg_re]
  ring

theorem half_actual_block_no_separator
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1)
    (R : I→Matrix (A⊕B) (A⊕B) ℂ) (hR : ∀ i,PPTActivationEffects.OrthogonalProjection (R i))
    (havg : ((∑ i,(p i:ℂ)•R i)-(1/2:ℂ)•(1:Matrix (A⊕B) (A⊕B) ℂ)).PosSemidef)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (xP : X.PosSemidef) (yP : Y.PosSemidef)
    (hs : ∀ i,(R i*Matrix.fromBlocks (-X) 0 0 Y*R i).PosSemidef) :
    0≤(Matrix.fromBlocks (-X) 0 0 Y).trace.re := by
  classical
  let T := fun i => (R i).toBlocks₁₁
  let D := fun i => (R i).toBlocks₂₂
  let C := fun i => (R i).toBlocks₂₁
  have tH (i : I) : (T i).IsHermitian :=
    (hR i).1.submatrix Sum.inl
  have dH (i : I) : (D i).IsHermitian :=
    (hR i).1.submatrix Sum.inr
  have off (i : I) : (C i)ᴴ=(R i).toBlocks₁₂ := by
    ext a b
    exact congrFun (congrFun (hR i).1.eq (Sum.inl a)) (Sum.inr b)
  have rep i : Matrix.fromBlocks (T i) (C i)ᴴ (C i) (D i)=R i := by
    rw [off]
    exact Matrix.fromBlocks_toBlocks _
  have pD (i : I) : C i*(C i)ᴴ=D i-D i*D i := by
    let F := Matrix.fromBlocks (T i) (C i)ᴴ (C i) (D i)
    have key : (F*F).toBlocks₂₂=(F).toBlocks₂₂ := by
      have eq : F=R i := rep i
      rw [eq,(hR i).2]
    dsimp only [F] at key
    rw [Matrix.fromBlocks_multiply] at key
    exact eq_sub_of_add_eq key
  have avg : ((∑ i,(p i:ℂ)•T i)-(1/2:ℂ)•(1:Matrix A A ℂ)).PosSemidef := by
    convert havg.submatrix (Sum.inl : A→A⊕B) using 1
    ext a b
    simp [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply, Matrix.sum_apply, T,
      Matrix.toBlocks₁₁,Matrix.one_apply]
  have hcomp (i : I) : ((C i)ᴴ*Y*C i-T i*X*T i).PosSemidef := by
    have h := (hs i).submatrix (Sum.inl : A→A⊕B)
    have rr := rep i
    rw [←rr] at h
    simp only [Matrix.fromBlocks_multiply] at h
    change (((T i * -X + (C i)ᴴ * (0:Matrix B A ℂ))*T i +
      (T i*(0:Matrix A B ℂ)+(C i)ᴴ*Y)*C i)).PosSemidef at h
    simpa only [Matrix.mul_neg, Matrix.neg_mul,Matrix.mul_zero,add_zero,zero_add,sub_eq_add_neg,
      add_comm] using h
  rw [sumBlockTrace]
  exact sub_nonneg.mpr (half_trace_compression_obstruction p p0 ps T D C tH dH pD avg X Y xP yP hcomp)

#print axioms half_actual_block_no_separator
end
end PPTActivationHalf
