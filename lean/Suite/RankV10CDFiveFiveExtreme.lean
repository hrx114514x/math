import Suite.RankV10CDFiveFiveCert
import Suite.RankV10PSDGramSummandPullback

namespace PPTRank.CDFiveFive
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

abbrev D := Matrix (Fin 8) (Fin 8) ℂ
abbrev M := Matrix P P ℂ

def colValue (H G : D) (k : K) : ℂ :=
  match colPair k with
  | .inl (r,s) => H r s
  | .inr (r,s) => G r s

theorem colPair_left_checked : ∀ k : Fin 64,
    colPair (Fin.castAdd 63 k) = .inl (finProdFinEquiv.symm k) := by native_decide

theorem colPair_right_checked : ∀ k : Fin 63,
    colPair (Fin.natAdd 64 k) = .inr (finProdFinEquiv.symm k.succ) := by native_decide

theorem cd_sum_col_pair (F G : L→ℂ) (hg : G (0,0)=0) :
    (∑ k : K, match colPair k with | .inl rs => F rs | .inr rs => G rs) =
      (∑ rs : L,F rs)+(∑ rs : L,G rs) := by
  let e : Fin 64 ⊕ Fin 63 ≃ K := finSumFinEquiv
  let f (k : K) := match colPair k with | .inl rs => F rs | .inr rs => G rs
  change (∑ k : K,f k)=_
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  have L' : (∑ k : Fin 64,f (e (.inl k)))=(∑ rs : L,F rs) := by
    simp only [f,e,finSumFinEquiv_apply_left,colPair_left_checked]
    exact Equiv.sum_comp finProdFinEquiv.symm F
  have R' : (∑ k : Fin 63,f (e (.inr k)))=(∑ rs : L,G rs) := by
    have H0 : finProdFinEquiv.symm (0 : Fin 64)=((0,0):L) := by decide
    have Q : (∑ k : Fin 64,G (finProdFinEquiv.symm k)) =
        G (finProdFinEquiv.symm (0:Fin 64)) +
          ∑ k : Fin 63,G (finProdFinEquiv.symm k.succ) :=
      Fin.sum_univ_succ (n:=63) (fun k : Fin 64=>G ((@finProdFinEquiv 8 8).symm k))
    rw [H0,hg,zero_add] at Q
    calc
      _ = (∑ k : Fin 63,G (finProdFinEquiv.symm k.succ)) := by
        apply Finset.sum_congr rfl
        intro k _
        change (match colPair (Fin.natAdd 64 k) with | .inl rs=>F rs | .inr rs=>G rs)=_
        rw [colPair_right_checked]
      _ = (∑ k : Fin 64,G (finProdFinEquiv.symm k)) := Q.symm
      _ = _ := Equiv.sum_comp finProdFinEquiv.symm G
  rw [L',R']

noncomputable def geom (H : D) : M := CCᴴ*H*CC

theorem c_real_star (r : Fin 8) (p : P) : star (CC r p)=CC r p := by
  change star (((CD r p):ℤ):ℂ)=((CD r p):ℤ)
  simp

theorem geom_apply (H : D) (p q : P) :
    geom H p q = ∑ rs : L, ((CD rs.1 p*CD rs.2 q:ℤ):ℂ)*H rs.1 rs.2 := by
  simp only [geom,Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply,c_real_star]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  change (((CD r p:ℤ):ℂ)*H r s)*((CD s q:ℤ):ℂ) = _
  push_cast
  ring

theorem geom_equal_after_partial_forces_zero (H G : D) (hg : G 0 0=0)
    (E : partialFirst (geom H)=geom G) : H=0 := by
  have h (i : K) : ∑ j : K,(coef i j:ℂ)*colValue H G j=0 := by
    let p := (rowPair i).1
    let q := (rowPair i).2
    let F (rs : L) := ((CD rs.1 (q.1,p.2)*CD rs.2 (p.1,q.2):ℤ):ℂ)*H rs.1 rs.2
    let G' (rs : L) := ((-(CD rs.1 p*CD rs.2 q):ℤ):ℂ)*G rs.1 rs.2
    have H0 : G' (0,0)=0 := by simp [G',hg]
    have eq (j : K) : (coef i j:ℂ)*colValue H G j=
        match colPair j with | .inl rs=>F rs | .inr rs=>G' rs := by
      cases cc : colPair j with
      | inl rs => rcases rs with ⟨r,s⟩; simp only [coef,colValue,cc,F,p,q]
      | inr rs => rcases rs with ⟨r,s⟩; simp only [coef,colValue,cc,G',p,q]
    simp_rw [eq]
    rw [cd_sum_col_pair F G' H0]
    have hh := congrFun (congrFun E p) q
    change geom H (q.1,p.2) (p.1,q.2)=geom G p q at hh
    rw [geom_apply,geom_apply] at hh
    change (∑ rs : L,F rs)=(∑ rs : L,((CD rs.1 p*CD rs.2 q:ℤ):ℂ)*G rs.1 rs.2) at hh
    rw [hh]
    have ge (rs : L) : G' rs = -(((CD rs.1 p*CD rs.2 q:ℤ):ℂ)*G rs.1 rs.2) := by
      simp only [G',Int.cast_neg,neg_mul]
    simp_rw [ge,Finset.sum_neg_distrib,add_neg_cancel]
  have z := actual_coefficient_kernel_zero (colValue H G) h
  ext r s
  let k : Fin 64 := finProdFinEquiv (r,s)
  have t := z (Fin.castAdd 63 k)
  simpa only [colValue,colPair_left_checked,k,Equiv.symm_apply_apply,Matrix.zero_apply] using t

theorem geom_sub_scalar (H : D) (c : ℂ) :
    geom (H-c • (1:D))=geom H-c • W := by
  rw [W_gram]
  simp only [geom,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul]

theorem geom_pt_scalar (H G : D) (h : partialFirst (geom H)=geom G) :
    H=G 0 0 • (1:D) := by
  let c := G 0 0
  have hh : partialFirst (geom (H-c • (1:D)))=geom (G-c • (1:D)) := by
    rw [geom_sub_scalar,geom_sub_scalar]
    change partialFirst (geom H)-c • partialFirst W=geom G-c • W
    rw [h,W_ppt.2.2]
  have h0 : (G-c • (1:D)) 0 0=0 := by simp [c]
  exact sub_eq_zero.mp (geom_equal_after_partial_forces_zero _ _ h0 hh)

theorem W_extreme :
    ∀ Y Z : M,Y+Z=W→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ) • W := by
  intro Y Z h hy hyt hz hzt
  let R := sel * invPick.map CZ
  have hR : CC*R=1 := CD_right_inverse
  have hY : Y+Z=CCᴴ*CC := h.trans W_gram
  have hT : partialFirst Y+partialFirst Z=CCᴴ*CC := by
    change partialFirst (Y+Z)=CCᴴ*CC
    rw [h,W_ppt.2.2,W_gram]
  obtain ⟨hp,ho⟩ := psd_gram_summand_pullback_from_right_inverse CC R hR Y Z hY hy hz
  obtain ⟨_,ht⟩ := psd_gram_summand_pullback_from_right_inverse CC R hR _ _ hT hyt hzt
  let H := Rᴴ*Y*R
  let G := Rᴴ*(partialFirst Y)*R
  have yE : Y=geom H := ho
  have tE : partialFirst Y=geom G := ht
  have gE : partialFirst (geom H)=geom G := by rw [←yE,tE]
  have Hs := geom_pt_scalar H G gE
  have hHp : H.PosSemidef := hp
  have hc : 0≤G 0 0 := by
    rw [Hs,Matrix.smul_one_eq_diagonal,Matrix.posSemidef_diagonal_iff] at hHp
    exact hHp 0
  have r0 := Complex.nonneg_iff.mp hc
  have realc : ((G 0 0).re:ℂ)=G 0 0 := by
    apply Complex.ext
    · simp
    · simpa using r0.2
  refine ⟨(G 0 0).re,r0.1,?_⟩
  rw [realc,yE,Hs,W_gram]
  simp only [geom,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

/-- The original explicit CD construction really attains the rank
eight lower bound at actual local ranks (5,5), in the complex PPT cone. -/
theorem five_five_witness :
    ∃ X : M, X.PosSemidef ∧ (partialFirst X).PosSemidef ∧
      X.rank=8 ∧ (TilesEdge.firstMarginal X).rank=5 ∧ (TilesEdge.secondMarginal X).rank=5 ∧
      (∀ Y Z : M,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
        Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ) • X) :=
  ⟨W,W_ppt.1,W_ppt.2.1,W_rank,W_marginal_ranks.1,W_marginal_ranks.2,W_extreme⟩

end PPTRank.CDFiveFive
#print axioms PPTRank.CDFiveFive.W_extreme
#print axioms PPTRank.CDFiveFive.five_five_witness

