import Suite.RankV10LiteralEdgeSummandInheritance
import Suite.RankV10TilesMarginalFull
import Suite.RankV10EdgeRetainedSupportLedger
import Mathlib.Analysis.InnerProductSpace.Adjoint
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 1500000

theorem marginalHermitian_range_perp_eq_ker {I : Type*} [Fintype I] [DecidableEq I]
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

/-- Positive matrix sum has exactly the algebraic join of the two actual ranges. -/
theorem psd_matrix_range_add_eq_sup {I : Type*} [Fintype I]
    (Y Z : Matrix I I ℂ) (y : Y.PosSemidef) (z : Z.PosSemidef) :
    LinearMap.range (Y+Z).mulVecLin = LinearMap.range Y.mulVecLin ⊔ LinearMap.range Z.mulVecLin := by
  classical
  let lv := WithLp.equiv 2 (I→ℂ)
  let U := LinearMap.range (Matrix.toEuclideanLin Y)
  let V := LinearMap.range (Matrix.toEuclideanLin Z)
  let T := LinearMap.range (Matrix.toEuclideanLin (Y+Z))
  have hp (M : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
      Matrix.toEuclideanLin M v=0 ↔ M*ᵥ(lv v)=0 := by
    constructor
    · intro h
      simpa only [lv,Matrix.piLp_equiv_toEuclideanLin_apply,WithLp.equiv_zero] using congrArg lv h
    · intro h
      apply lv.injective
      simpa only [lv,Matrix.piLp_equiv_toEuclideanLin_apply,WithLp.equiv_zero] using h
  have ker : LinearMap.ker (Matrix.toEuclideanLin (Y+Z)) =
      LinearMap.ker (Matrix.toEuclideanLin Y) ⊓ LinearMap.ker (Matrix.toEuclideanLin Z) := by
    ext v
    simp only [LinearMap.mem_ker,Submodule.mem_inf,hp]
    let u := lv v
    change (Y+Z)*ᵥu=0 ↔ Y*ᵥu=0 ∧ Z*ᵥu=0
    constructor
    · intro hm
      have sum : star u ⬝ᵥ (Y*ᵥ u) + star u ⬝ᵥ (Z*ᵥ u)=0 := by
        rw [←dotProduct_add,←Matrix.add_mulVec,hm,dotProduct_zero]
      obtain ⟨hy,hz⟩ := (add_eq_zero_iff_of_nonneg (y.2 u) (z.2 u)).mp sum
      exact ⟨(y.dotProduct_mulVec_zero_iff u).mp hy,(z.dotProduct_mulVec_zero_iff u).mp hz⟩
    · rintro ⟨a,b⟩
      rw [Matrix.add_mulVec,a,b,add_zero]
  have K : Tᗮ=(U ⊔ V)ᗮ := by
    change (LinearMap.range (Matrix.toEuclideanLin (Y+Z)))ᗮ = (U⊔V)ᗮ
    rw [marginalHermitian_range_perp_eq_ker _ (y.add z).isHermitian,ker,←Submodule.inf_orthogonal]
    change _ = (LinearMap.range (Matrix.toEuclideanLin Y))ᗮ ⊓
      (LinearMap.range (Matrix.toEuclideanLin Z))ᗮ
    rw [marginalHermitian_range_perp_eq_ker _ y.isHermitian,marginalHermitian_range_perp_eq_ker _ z.isHermitian]
  have K' := congrArg Submodule.orthogonal K
  rw [Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal] at K'
  have equiv_range (M : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
      x ∈ LinearMap.range (Matrix.toEuclideanLin M) ↔ lv x ∈ LinearMap.range M.mulVecLin := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨lv v,(Matrix.piLp_equiv_toEuclideanLin_apply M v).symm⟩
    · rintro ⟨v,hv⟩
      refine ⟨lv.symm v,lv.injective ?_⟩
      rw [show lv (Matrix.toEuclideanLin M (lv.symm v))=M*ᵥv by
        simpa only [lv,Equiv.apply_symm_apply] using
          Matrix.piLp_equiv_toEuclideanLin_apply M (lv.symm v)]
      exact hv
  ext x
  change x∈LinearMap.range (Y+Z).mulVecLin ↔ _
  have tx : x∈LinearMap.range (Y+Z).mulVecLin ↔ lv.symm x∈T := by
    simpa only [lv,Equiv.apply_symm_apply] using (equiv_range (Y+Z) (lv.symm x)).symm
  rw [tx,K']
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp h
    have H := congrArg lv huv
    change lv u + lv v=lv (lv.symm x) at H
    rw [Equiv.apply_symm_apply] at H
    exact Submodule.mem_sup.mpr ⟨lv u,(equiv_range _ _).mp hu,lv v,(equiv_range _ _).mp hv,H⟩
  · intro h
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨lv.symm u, (equiv_range _ _).mpr ?_, lv.symm v, (equiv_range _ _).mpr ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply]
    · apply lv.injective
      change lv (lv.symm u)+lv (lv.symm v)=lv (lv.symm x)
      simpa only [Equiv.apply_symm_apply] using huv


private theorem matrix_posSemidef_sum {I K : Type*} [Fintype I] (s : Finset K)
    (M : K → Matrix I I ℂ) (h : ∀ k∈s,(M k).PosSemidef) : (∑ k ∈ s, M k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

open TilesEdge in
theorem actual_marginal_supports_of_ppt_sum
    {I J : Type*} [Fintype I] [Fintype J] (Y Z : Matrix (I×J) (I×J) ℂ)
    (yp : Y.PosSemidef) (zp : Z.PosSemidef) :
    LinearMap.range (firstMarginal (Y+Z)).mulVecLin =
      LinearMap.range (firstMarginal Y).mulVecLin ⊔ LinearMap.range (firstMarginal Z).mulVecLin ∧
    LinearMap.range (secondMarginal (Y+Z)).mulVecLin =
      LinearMap.range (secondMarginal Y).mulVecLin ⊔ LinearMap.range (secondMarginal Z).mulVecLin := by
  have h₁ (X : Matrix (I×J) (I×J) ℂ) (hx : X.PosSemidef) : (firstMarginal X).PosSemidef := by
    have e : firstMarginal X = ∑ b : J, X.submatrix (fun i : I => (i,b)) (fun i : I => (i,b)) := by
      ext i j
      simp [firstMarginal,Matrix.sum_apply]
    rw [e]
    exact matrix_posSemidef_sum _ _ (fun b _ => hx.submatrix _)
  have h₂ (X : Matrix (I×J) (I×J) ℂ) (hx : X.PosSemidef) : (secondMarginal X).PosSemidef := by
    have e : secondMarginal X = ∑ a : I, X.submatrix (fun i : J => (a,i)) (fun i : J => (a,i)) := by
      ext i j
      simp [secondMarginal,Matrix.sum_apply]
    rw [e]
    exact matrix_posSemidef_sum _ _ (fun a _ => hx.submatrix _)
  have E₁ : firstMarginal (Y+Z)=firstMarginal Y+firstMarginal Z := by
    ext i j
    simp [firstMarginal,Finset.sum_add_distrib]
  have E₂ : secondMarginal (Y+Z)=secondMarginal Y+secondMarginal Z := by
    ext i j
    simp [secondMarginal,Finset.sum_add_distrib]
  rw [E₁,E₂]
  exact ⟨psd_matrix_range_add_eq_sup _ _ (h₁ Y yp) (h₁ Z zp),
    psd_matrix_range_add_eq_sup _ _ (h₂ Y yp) (h₂ Z zp)⟩

open TilesEdge in
theorem actual_saturated_edge_marginal_support_complements
    {I J : Type} [Fintype I] [Fintype J] (Y Z : Matrix (I×J) (I×J) ℂ)
    (yp : Y.PosSemidef) (zp : Z.PosSemidef) (d : ℕ)
    (ha : Fintype.card I=3*(d+1))
    (haY : Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin)=3)
    (aFull : LinearMap.range (firstMarginal (Y+Z)).mulVecLin=⊤)
    (bFull : LinearMap.range (secondMarginal (Y+Z)).mulVecLin=⊤)
    (fullRank : Module.finrank ℂ (LinearMap.range (Y+Z).mulVecLin)=Fintype.card J+(d+1))
    (coreRank : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=
      Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)+1)
    (rankAdd : Module.finrank ℂ (LinearMap.range Y.mulVecLin)+
      Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
      Module.finrank ℂ (LinearMap.range (Y+Z).mulVecLin))
    (localLe : Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range Z.mulVecLin))
    (edgeCap : Module.finrank ℂ (LinearMap.range (firstMarginal Z).mulVecLin) ≤
      3*(Module.finrank ℂ (LinearMap.range Z.mulVecLin) -
        Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin))) :
    IsCompl (LinearMap.range (firstMarginal Y).mulVecLin) (LinearMap.range (firstMarginal Z).mulVecLin) ∧
    IsCompl (LinearMap.range (secondMarginal Y).mulVecLin) (LinearMap.range (secondMarginal Z).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.range (firstMarginal Z).mulVecLin)=3*d ∧
    Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)=
      Fintype.card J - Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
      Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)+d := by
  obtain ⟨aS,bS⟩ := actual_marginal_supports_of_ppt_sum Y Z yp zp
  have rr := saturated_edge_retained_core_complement_both
    (LinearMap.range (firstMarginal Y).mulVecLin) (LinearMap.range (firstMarginal Z).mulVecLin)
    (LinearMap.range (secondMarginal Y).mulVecLin) (LinearMap.range (secondMarginal Z).mulVecLin)
    d _ _ _ (by simpa using ha) haY rfl (aS.symm.trans aFull) (bS.symm.trans bFull)
    (by simpa using fullRank) (by rw [←coreRank,rankAdd]) localLe edgeCap
  simpa only [Module.finrank_fintype_fun_eq_card] using rr

#print axioms actual_saturated_edge_marginal_support_complements
#print axioms psd_matrix_range_add_eq_sup
#print axioms actual_marginal_supports_of_ppt_sum
end PPTRank
