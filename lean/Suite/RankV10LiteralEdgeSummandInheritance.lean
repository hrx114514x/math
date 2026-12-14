import Suite.RankV10LiteralEdgeBoundBase
import Mathlib.Analysis.InnerProductSpace.Adjoint
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 1500000

private theorem hermitian_range_perp_eq_ker {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (h : H.IsHermitian) :
    (LinearMap.range (Matrix.toEuclideanLin H))ᗮ =
      LinearMap.ker (Matrix.toEuclideanLin H) := by
  let T := Matrix.toEuclideanLin H
  have hs : LinearMap.adjoint T = T := by
    change LinearMap.adjoint (Matrix.toEuclideanLin H) = Matrix.toEuclideanLin H
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h.eq]
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_orthogonal]
  change (∀ y ∈ LinearMap.range T, ⟪y,x⟫_ℂ=0) ↔ T x=0
  have eq (y : EuclideanSpace ℂ I) : ⟪T y,x⟫_ℂ=⟪y,T x⟫_ℂ := by
    rw [←LinearMap.adjoint_inner_right,hs]
  constructor
  · intro hx
    have z := hx (T (T x)) (LinearMap.mem_range_self T (T x))
    rw [eq] at z
    exact inner_self_eq_zero.mp z
  · rintro hx _ ⟨y,rfl⟩
    rw [eq,hx,inner_zero_right]

/-- The actual range of a positive summand is contained in that of the sum. -/
theorem psd_summand_actual_matrix_range_le {I : Type*} [Fintype I]
    (Y Z : Matrix I I ℂ) (y : Y.PosSemidef) (z : Z.PosSemidef) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.range (Y+Z).mulVecLin := by
  classical
  have ker : LinearMap.ker (Matrix.toEuclideanLin (Y+Z)) ≤ LinearMap.ker (Matrix.toEuclideanLin Y) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hm : (Y+Z)*ᵥ (WithLp.equiv 2 (I→ℂ) v) = 0 := by
      simpa only [Matrix.piLp_equiv_toEuclideanLin_apply,WithLp.equiv_zero] using
        congrArg (WithLp.equiv 2 (I→ℂ)) hv
    let u := WithLp.equiv 2 (I→ℂ) v
    have sum : star u ⬝ᵥ (Y*ᵥ u) + star u ⬝ᵥ (Z*ᵥ u)=0 := by
      rw [←dotProduct_add,←Matrix.add_mulVec,hm,dotProduct_zero]
    have py := y.2 u
    have pz := z.2 u
    have yz : star u ⬝ᵥ (Y*ᵥ u)=0 :=
      (add_eq_zero_iff_of_nonneg py pz).mp sum |>.1
    have zero := (y.dotProduct_mulVec_zero_iff u).mp yz
    apply (WithLp.equiv 2 (I→ℂ)).injective
    simpa only [Matrix.piLp_equiv_toEuclideanLin_apply,WithLp.equiv_zero] using zero
  rw [←hermitian_range_perp_eq_ker _ (y.add z).isHermitian,
      ←hermitian_range_perp_eq_ker _ y.isHermitian] at ker
  have K := Submodule.orthogonal_le ker
  rw [Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal] at K
  rintro x ⟨v,hv⟩
  let lv := WithLp.equiv 2 (I→ℂ)
  obtain ⟨w,hw⟩ := K (LinearMap.mem_range_self (Matrix.toEuclideanLin Y) (lv.symm v))
  refine ⟨lv w,?_⟩
  change (Y+Z)*ᵥ (lv w)=x
  apply (show (Y+Z)*ᵥ lv w=Y*ᵥ v from ?_).trans hv
  simpa only [lv, Matrix.piLp_equiv_toEuclideanLin_apply, Equiv.apply_symm_apply] using
    congrArg lv hw

/-- The source edge condition is inherited in both partial-conjugate orientations. -/
theorem literal_edge_inherited_by_ppt_summand {I J : Type} [Fintype I] [Fintype J]
    (Y Z : Matrix (I×J) (I×J) ℂ) (y : Y.PosSemidef) (z : Z.PosSemidef)
    (yp : (partialFirst Y).PosSemidef) (zp : (partialFirst Z).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) (Y+Z)) : LiteralPPTEdge (I:=I) (J:=J) Y := by
  intro a b nz mem mp
  have ep := edge a b nz (psd_summand_actual_matrix_range_le Y Z y z mem)
  apply ep
  have e : partialFirst (Y+Z)=partialFirst Y+partialFirst Z := rfl
  rw [e]
  exact psd_summand_actual_matrix_range_le _ _ yp zp mp

#print axioms psd_summand_actual_matrix_range_le
#print axioms literal_edge_inherited_by_ppt_summand
end PPTRank
