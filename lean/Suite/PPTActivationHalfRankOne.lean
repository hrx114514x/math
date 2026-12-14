import Suite.PPTActivationHalfCone
import Suite.PPTActivationHalfRealTraceDual
namespace PPTActivationHalf
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

theorem complement_is_projection (Q : Matrix D D ℂ) (hQ : PPTActivationEffects.OrthogonalProjection Q) :
    PPTActivationEffects.OrthogonalProjection (1-Q) := by
  refine ⟨PPTActivationEffects.complement_herm hQ,?_⟩
  rw [Matrix.mul_sub,Matrix.mul_one,show (1-Q)*Q=0 from PPTActivationEffects.complement_mul_vanish hQ,sub_zero]

theorem halfCone_dual_sandwich (R : I→Matrix D D ℂ) (hR : ∀ i,PPTActivationEffects.OrthogonalProjection (R i))
    (W : Matrix D D ℂ) (hW : W.IsHermitian)
    (dual : ∀ Z∈halfCone R, Z.IsHermitian → 0≤(W*Z).trace.re) :
    ∀ i,(R i*W*R i).PosSemidef := by
  classical
  intro i
  let K := R i*W*R i
  have hK : K.IsHermitian := by
    change Kᴴ=K
    simp [K,Matrix.conjTranspose_mul,(hR i).1.eq,hW.eq,Matrix.mul_assoc]
  refine ⟨hK,fun v=>?_⟩
  let F : Matrix D Unit ℂ := Matrix.of fun a _=>v a
  let Z := R i*(F*Fᴴ)*R i
  have pos : Z.PosSemidef := by
    simpa only [(hR i).1.eq] using (Matrix.posSemidef_self_mul_conjTranspose F).mul_mul_conjTranspose_same (R i)
  have fixes : R i*Z*R i=Z := by
    simp only [Z,Matrix.mul_assoc,←Matrix.mul_assoc (F*Fᴴ) (R i) (R i), (hR i).2]
    rw [←Matrix.mul_assoc (R i) (R i), (hR i).2]
  have belongs : Z∈halfCone R := by
    refine ⟨fun j=>if j=i then Z else 0,fun j=>?_,by simp⟩
    by_cases j2 : j=i
    · subst j; simp [pos,fixes]
    · simp [j2,Matrix.PosSemidef.zero]
  have positive : 0≤(W*Z).trace.re := dual Z belongs pos.1
  have eq : (W*Z).trace=(Fᴴ*K*F).trace := by
    calc
      _ = (R i*(W*R i)*(F*Fᴴ)).trace := by
        unfold Z
        rw [←Matrix.mul_assoc W,Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = (Fᴴ*K*F).trace := by
        rw [show R i*(W*R i)*(F*Fᴴ)=(K*F)*Fᴴ by simp only [K,Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm,←Matrix.mul_assoc]
  rw [eq] at positive
  have quad : (Fᴴ*K*F).trace=star v ⬝ᵥ (K*ᵥv) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply, Matrix.mulVec,dotProduct,F]
  rw [quad] at positive
  refine Complex.nonneg_iff.mpr ⟨positive,?_⟩
  have hU : (Fᴴ*K*F).IsHermitian := by
    change (Fᴴ*K*F)ᴴ=Fᴴ*K*F
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hK.eq,Matrix.mul_assoc]
  have q := congrArg Matrix.trace hU.eq
  rw [Matrix.trace_conjTranspose,quad] at q
  have im := congrArg Complex.im q
  simp only [Complex.star_def,Complex.conj_im] at im
  linarith


#print axioms halfCone_dual_sandwich
end
end PPTActivationHalf
