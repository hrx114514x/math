import Suite.RankV10EdgeExplicitGramCoordinates
import Suite.RankV10EdgeFullMarginalKernel
import Suite.RankV10EdgeDeflatedBox
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace PPTRank
open LeanSuite.GlueV10 TilesEdge
set_option maxHeartbeats 4600000

private theorem injection_of_full_actual_bilinear_support
    {I J K L E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) (Ai : Matrix K I ℂ) (Bi : Matrix L J ℂ)
    (ha : Ai*A=1) (hb : Bi*B=1) (Y : Matrix (K×L) (K×L) ℂ)
    (D : (K→ℂ)→ₗ[ℂ](L→ℂ)→ₗ[ℂ]E)
    (ey : Y=actualGramMatrix (fun x : K×L => D (Pi.basisFun ℂ K x.1) (Pi.basisFun ℂ L x.2)))
    (fa : ∀ x,(∀ y,D x y=0)→x=0) (fb : ∀ y,(∀ x,D x y=0)→y=0) :
    Module.finrank ℂ (LinearMap.range (firstMarginal (localCongr A B Y)).mulVecLin)=Fintype.card K ∧
    Module.finrank ℂ (LinearMap.range (secondMarginal (localCongr A B Y)).mulVecLin)=Fintype.card L := by
  classical
  let p := Aᴴ.mulVecLin
  let q := Bᴴ.mulVecLin
  let a := Pi.basisFun ℂ I
  let b := Pi.basisFun ℂ J
  let u := Pi.basisFun ℂ K
  let v := Pi.basisFun ℂ L
  have pa : Function.Surjective p := by
    intro x
    refine ⟨Aiᴴ*ᵥx,?_⟩
    change Aᴴ*ᵥ(Aiᴴ*ᵥx)=x
    rw [Matrix.mulVec_mulVec,←Matrix.conjTranspose_mul,ha,Matrix.conjTranspose_one,Matrix.one_mulVec]
  have qb : Function.Surjective q := by
    intro x
    refine ⟨Biᴴ*ᵥx,?_⟩
    change Bᴴ*ᵥ(Biᴴ*ᵥx)=x
    rw [Matrix.mulVec_mulVec,←Matrix.conjTranspose_mul,hb,Matrix.conjTranspose_one,Matrix.one_mulVec]
  have hA : (fun i k => star (u.equivFun (p (a i)) k))=A := by
    funext i k
    simp [u,p,a,Pi.basisFun_apply,Pi.basisFun_equivFun,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,
      Matrix.transpose_apply,Matrix.conjTranspose_apply]
  have hB : (fun j l => star (v.equivFun (q (b j)) l))=B := by
    funext i k
    simp [v,q,b,Pi.basisFun_apply,Pi.basisFun_equivFun,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,
      Matrix.transpose_apply,Matrix.conjTranspose_apply]
  have e := retained_gram_explicit_coordinate_congruence a b u v p q D
  rw [hA,hB,←ey] at e
  have xA := retained_gram_first_marginal_exact_local_rank a b p q pa qb D fa
  have xB := retained_gram_second_marginal_exact_local_rank a b p q pa qb D fb
  rw [e] at xA xB
  simp only [Module.finrank_fintype_fun_eq_card] at xA xB
  exact ⟨xA,xB⟩

theorem injection_of_local_full_PPT_preserves_actual_marginal_dimensions
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) (Ai : Matrix K I ℂ) (Bi : Matrix L J ℂ)
    (ha : Ai*A=1) (hb : Bi*B=1)
    (Y : Matrix (K×L) (K×L) ℂ) (yp : Y.PosSemidef) (ypt : (partialFirst Y).PosSemidef)
    (ya : LinearMap.range (firstMarginal Y).mulVecLin=⊤)
    (yb : LinearMap.range (secondMarginal Y).mulVecLin=⊤) :
    Module.finrank ℂ (LinearMap.range (firstMarginal (localCongr A B Y)).mulVecLin)=Fintype.card K ∧
    Module.finrank ℂ (LinearMap.range (secondMarginal (localCongr A B Y)).mulVecLin)=Fintype.card L := by
  classical
  obtain ⟨M,Mp,hM,_,_⟩ := ppt_has_crossed_columns Y yp ypt
  let D := exactSpanFamily (euclideanColumn M)
  have fa (x : K→ℂ) (hx : ∀ y,D x y=0) : x=0 :=
    first_full_marginal_excludes_common_product_kernel Y ya x
      (fun y => exactSpanFamily_contract_kernel Y M hM x y (hx y))
  have fb (y : L→ℂ) (hy : ∀ x,D x y=0) : y=0 :=
    second_full_marginal_excludes_common_product_kernel Y yb y
      (fun x => exactSpanFamily_contract_kernel Y M hM x y (hy x))
  exact @injection_of_full_actual_bilinear_support I J K L
    (Submodule.span ℂ (Set.range (euclideanColumn M)))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    A B Ai Bi ha hb Y D (exactSpanFamily_actualGram Y M hM) fa fb

theorem injection_of_literal_edge_preserves_actual_marginal_dimensions
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) (Ai : Matrix K I ℂ) (Bi : Matrix L J ℂ)
    (ha : Ai*A=1) (hb : Bi*B=1)
    (Y : Matrix (K×L) (K×L) ℂ) (yp : Y.PosSemidef) (ypt : (partialFirst Y).PosSemidef)
    (ye : LiteralPPTEdge (I:=K) (J:=L) Y) :
    Module.finrank ℂ (LinearMap.range (firstMarginal (localCongr A B Y)).mulVecLin)=
      Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.range (secondMarginal (localCongr A B Y)).mulVecLin)=
      Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin) := by
  obtain ⟨m,n,W,Lm,Rn,Lmi,Rni,hLm,hRn,ey,wp,wt,_,wa,wb,rA,rB,_⟩ :=
    literal_ppt_edge_deflated_actual_box Y yp ypt ye
  have a1 : (Lmi*Ai)*(A*Lm)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc Ai,ha,Matrix.one_mul,hLm]
  have b1 : (Rni*Bi)*(B*Rn)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc Bi,hb,Matrix.one_mul,hRn]
  have h := injection_of_local_full_PPT_preserves_actual_marginal_dimensions
    (A*Lm) (B*Rn) (Lmi*Ai) (Rni*Bi) a1 b1 W wp wt wa wb
  have e : localCongr A B Y=localCongr (A*Lm) (B*Rn) W := by rw [ey,localCongr_comp]
  rw [e]
  simpa only [Fintype.card_fin,rA,rB] using h

#print axioms injection_of_literal_edge_preserves_actual_marginal_dimensions
end PPTRank
