import Suite.RankV10InnerGramIncrement
import Suite.RankMatrixGram

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 120000

theorem finite_psd_has_gram_factor
    {J : Type*} [Fintype J] (K : Matrix J J ℂ) (psd : K.PosSemidef) :
    ∃ (z : J→EuclideanSpace ℂ J), actualGramMatrix z=K := by
  obtain ⟨M,hM⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp psd
  let z (j : J) := (EuclideanSpace.equiv J ℂ).symm (fun i => M i j)
  refine ⟨z,?_⟩
  ext i j
  rw [hM]
  change ⟪z i,z j⟫_ℂ=(Mᴴ*M) i j
  rw [PiLp.inner_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [z,RCLike.inner_apply,mul_comm]

/-- Build the genuine inner PPT extension using only the old Gram
spaces, one added projected row, and the PSD inner correction. The
partial-transpose rank increases by exactly the correction's rank. -/
private theorem actual_projected_inner_increment_from_factor
    {I J E E' R : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (c : I→J→E) (cp : I→J→E') (d : J→E) (dp : J→E')
    (cross : CrossGram c cp)
    (mixed : ∀ i j k, ⟪cp i j,dp k⟫_ℂ=⟪d j,c i k⟫_ℂ)
    (spanOld : Submodule.span ℂ (Set.range fun p : I×J => cp p.1 p.2)=⊤)
    (zR : J→R) (spanR : Submodule.span ℂ (Set.range zR)=⊤)
    (correct : actualGramMatrix zR=actualGramMatrix d-actualGramMatrix dp) :
    let X := actualGramMatrix (fun p : Option I × J => p.1.elim (d p.2) (fun i=>c i p.2))
    X.PosSemidef ∧ (partialFirst X).PosSemidef ∧
      Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin) =
        Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin) +
        Module.finrank ℂ (LinearMap.range (actualGramMatrix d-actualGramMatrix dp).mulVecLin) := by
  classical
  let e := (WithLp.equiv 2 (E'×R)).symm
  let F (p : Option I × J) := p.1.elim (d p.2) (fun i=>c i p.2)
  let G (p : Option I × J) : WithLp 2 (E'×R) :=
    p.1.elim (e (dp p.2,zR p.2)) (fun i => e (cp i p.2,0))
  have mixAdj (i : I) (j k : J) : ⟪dp j,cp i k⟫_ℂ=⟪c i j,d k⟫_ℂ := by
    calc
      _ = (starRingEnd ℂ) ⟪cp i k,dp j⟫_ℂ := (inner_conj_symm (dp j) (cp i k)).symm
      _ = (starRingEnd ℂ) ⟪d k,c i j⟫_ℂ := congrArg (starRingEnd ℂ) (mixed i k j)
      _ = _ := inner_conj_symm (c i j) (d k)
  have HP : partialFirst (actualGramMatrix F)=actualGramMatrix G := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change ⟪F (k,j),F (i,l)⟫_ℂ=⟪G (i,j),G (k,l)⟫_ℂ
    cases i <;> cases k
    · have h := congrFun (congrFun correct j) l
      change ⟪zR j,zR l⟫_ℂ=⟪d j,d l⟫_ℂ-⟪dp j,dp l⟫_ℂ at h
      change ⟪d j,d l⟫_ℂ = ⟪e (dp j,zR j),e (dp l,zR l)⟫_ℂ
      rw [WithLp.prod_inner_apply (𝕜:=ℂ)]
      change ⟪d j,d l⟫_ℂ = ⟪dp j,dp l⟫_ℂ + ⟪zR j,zR l⟫_ℂ
      rw [h]
      abel
    · rename_i i
      change ⟪c i j,d l⟫_ℂ = ⟪e (dp j,zR j),e (cp i l,0)⟫_ℂ
      rw [WithLp.prod_inner_apply (𝕜:=ℂ)]
      change ⟪c i j,d l⟫_ℂ = ⟪dp j,cp i l⟫_ℂ + ⟪zR j,(0:R)⟫_ℂ
      rw [inner_zero_right,add_zero]
      exact (mixAdj i j l).symm
    · rename_i i
      change ⟪d j,c i l⟫_ℂ = ⟪e (cp i j,0),e (dp l,zR l)⟫_ℂ
      rw [WithLp.prod_inner_apply (𝕜:=ℂ)]
      change ⟪d j,c i l⟫_ℂ = ⟪cp i j,dp l⟫_ℂ + ⟪(0:R),zR l⟫_ℂ
      rw [inner_zero_left,add_zero]
      exact (mixed i j l).symm
    · rename_i i k
      change ⟪c k j,c i l⟫_ℂ = ⟪e (cp i j,0),e (cp k l,0)⟫_ℂ
      rw [WithLp.prod_inner_apply (𝕜:=ℂ)]
      change ⟪c k j,c i l⟫_ℂ = ⟪cp i j,cp k l⟫_ℂ + ⟪(0:R),(0:R)⟫_ℂ
      rw [inner_zero_left,add_zero]
      exact (cross i k j l).symm
  let GS : (I×J) ⊕ J → WithLp 2 (E'×R) :=
    Sum.elim (fun i => e (cp i.1 i.2,0)) (fun j => e (dp j,zR j))
  have ranges : Set.range G=Set.range GS := by
    ext y
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      cases i with
      | none => exact ⟨Sum.inr j,rfl⟩
      | some i => exact ⟨Sum.inl (i,j),rfl⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | inl k => exact ⟨(some k.1,k.2),rfl⟩
      | inr j => exact ⟨(none,j),rfl⟩
  change (actualGramMatrix F).PosSemidef ∧ _ ∧ _
  refine ⟨actualGramMatrix_psd F,?_,?_⟩
  · rw [HP]
    exact actualGramMatrix_psd G
  · rw [HP,matrix_gram_range_finrank_eq_column_span G,ranges,←matrix_gram_range_finrank_eq_column_span GS,←correct]
    exact inner_gram_rank_increment (fun p : I×J=>cp p.1 p.2) dp zR spanOld spanR

/-- Build the genuine inner PPT extension using only the old Gram
spaces, one added projected row, and the PSD inner correction. The
partial-transpose rank increases by exactly the correction's rank. -/
theorem actual_projected_inner_extension_PPT_and_increment
    {I J E E' : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (c : I→J→E) (cp : I→J→E') (d : J→E) (dp : J→E')
    (cross : CrossGram c cp)
    (mixed : ∀ i j k, ⟪cp i j,dp k⟫_ℂ=⟪d j,c i k⟫_ℂ)
    (spanOld : Submodule.span ℂ (Set.range fun p : I×J => cp p.1 p.2)=⊤)
    (psd : (actualGramMatrix d-actualGramMatrix dp).PosSemidef) :
    let X := actualGramMatrix (fun p : Option I × J => p.1.elim (d p.2) (fun i=>c i p.2))
    X.PosSemidef ∧ (partialFirst X).PosSemidef ∧
      Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin) =
        Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin) +
        Module.finrank ℂ (LinearMap.range (actualGramMatrix d-actualGramMatrix dp).mulVecLin) := by
  classical
  let K := actualGramMatrix d - actualGramMatrix dp
  obtain ⟨z,hz⟩ := finite_psd_has_gram_factor K psd
  let R := Submodule.span ℂ (Set.range z)
  let zR (j : J) : R := ⟨z j,Submodule.subset_span ⟨j,rfl⟩⟩
  have spanR : Submodule.span ℂ (Set.range zR)=⊤ := by
    apply Submodule.map_injective_of_injective R.injective_subtype
    rw [Submodule.map_subtype_top,Submodule.map_span,←Set.range_comp']
    rfl
  have correct : actualGramMatrix zR=K := hz
  exact actual_projected_inner_increment_from_factor (R:=↥R) (E:=E) (E':=E') c cp d dp cross mixed spanOld zR spanR correct

end PPTRank

#print axioms PPTRank.actual_projected_inner_extension_PPT_and_increment
