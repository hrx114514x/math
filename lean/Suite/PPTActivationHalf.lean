import Suite.PPTActivationHalfRankOne
import Suite.PPTActivationHalfRealTraceDual
import Suite.PPTActivationHalfSpectrum
namespace PPTActivationHalf
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

theorem exclusion_from_average_half
    (Q : I→Matrix D D ℂ) (qP : ∀ i,PPTActivationEffects.OrthogonalProjection (Q i))
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1)
    (cap : ((1/2:ℂ)•(1:Matrix D D ℂ)-∑ i,(p i:ℂ)•Q i).PosSemidef) :
    ∃ E, PPTActivationEffects.IsExclusion Q E := by
  classical
  let R := fun i=> (1:Matrix D D ℂ)-Q i
  have hR i : PPTActivationEffects.OrthogonalProjection (R i) := complement_is_projection _ (qP i)
  have avg : ((∑ i,(p i:ℂ)•R i)-(1/2:ℂ)•(1:Matrix D D ℂ)).PosSemidef := by
    convert cap using 1
    simp only [R,smul_sub,Finset.sum_sub_distrib,weighted_one p ps]
    ext a b
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have mem : (1:Matrix D D ℂ)∈halfCone R := by
    by_contra h
    obtain ⟨f,u,fx,sep⟩ := geometric_hahn_banach_point_closed (halfCone_convex R) (isClosed_halfCone R) h
    have un : u<0 := by simpa using sep _ (halfCone_zero R)
    have fpos : ∀ Z∈halfCone R, 0≤f Z := by
      intro Z hZ
      by_contra! hneg
      let t := (u-1)/f Z
      have h0 : 0≤t := (div_pos_of_neg_of_neg (by linarith) hneg).le
      have ht := sep _ (halfCone_real_smul hZ h0)
      rw [map_smul,smul_eq_mul] at ht
      change u < ((u-1)/f Z)*f Z at ht
      rw [div_mul_cancel₀ _ hneg.ne] at ht
      linarith
    obtain ⟨W,hW,w⟩ := real_matrix_functional_trace f.toLinearMap
    have witness := halfCone_dual_sandwich R hR W hW (fun Z hZ hz => by
      rw [←w Z hz]
      exact fpos _ hZ)
    have good := half_no_hermitian_separator p p0 ps R hR avg W hW witness
    have bad := w (1:Matrix D D ℂ) Matrix.isHermitian_one
    simp only [Matrix.mul_one] at bad
    change f 1=W.trace.re at bad
    linarith
  obtain ⟨E,hE,sum⟩ := mem
  refine ⟨E,fun i=>(hE i).1,sum,fun i=>?_⟩
  calc
    _ = (R i*E i*R i)*Q i := by rw [(hE i).2]
    _ = 0 := by rw [Matrix.mul_assoc,show R i*Q i=0 from PPTActivationEffects.complement_mul_vanish (qP i),Matrix.mul_zero]

#print axioms exclusion_from_average_half
end
end PPTActivationHalf
