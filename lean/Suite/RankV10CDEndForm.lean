import Suite.RankV10CDLiteralSeparated

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev End := Matrix (Fin 3) (Fin 3) ℂ
def sat {N : ℕ} (H : Full N) : End := H.submatrix sRow sRow
def tailBlock {N : ℕ} (H : Full N) : End := H.submatrix tRow tRow

def vL {N : ℕ} (v : R N→ℂ) (i : Fin N) := v (.inl i)
def vS {N : ℕ} (v : R N→ℂ) (i : Fin 3) := v (sRow i)
def vT {N : ℕ} (v : R N→ℂ) (i : Fin 3) := v (tRow i)

noncomputable def bil {R : Type} [Fintype R] (B : Matrix R R ℂ) (u v : R→ℂ) : ℂ :=
  ∑ r,star (u r)*(B*ᵥv) r

noncomputable def overlap {N : ℕ} (v w : R N→ℂ) : ℂ :=
  ∑ i : Fin N,star (vL v i)*vL w i

theorem block_H_flip {N : ℕ} {H : Full N} (hH : H.IsHermitian)
    {i j : R N} (z : H i j=0) : H j i=0 := by
  have a := congrFun (congrFun hH j) i
  change star (H i j)=H j i at a
  simpa only [z,star_zero] using a.symm

theorem form_three_blocks {N : ℕ} (H : Full N) (hH : H.IsHermitian)
    (sep : Separated H) (c : ℂ) (hM : mid H=c • (1:Mid N))
    (v w : R N→ℂ) :
    form H v w = c*overlap v w + bil (sat H) (vS v) (vS w)
      + bil (tailBlock H) (vT v) (vT w) := by
  have L (i : Fin N) : (H*ᵥw) (.inl i)=(mid H*ᵥvL w) i := by
    change (∑ k : R N,H (.inl i) k*w k)=_
    rw [Fintype.sum_sum_type]
    simp only [sep.1,zero_mul,Finset.sum_const_zero,add_zero]
    rfl
  have S (i : Fin 3) : (H*ᵥw) (sRow i)=(sat H*ᵥvS w) i := by
    change (∑ k : R N,H (sRow i) k*w k)=_
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have t (j : Fin 3) : H (sRow i) (tRow j)=0 := block_H_flip hH (sep.2.2 j i)
    simp only [sRow,sep.2.1,tRow] at t ⊢
    simp only [t,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
    rfl
  have T (i : Fin 3) : (H*ᵥw) (tRow i)=(tailBlock H*ᵥvT w) i := by
    change (∑ k : R N,H (tRow i) k*w k)=_
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [tRow,sep.2.1,sep.2.2,zero_mul,Finset.sum_const_zero,zero_add]
    rfl
  unfold form
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i : Fin N,star (vL v i)*(H*ᵥw) (.inl i))+
    ((∑ i : Fin 3,star (vS v i)*(H*ᵥw) (sRow i))+
     (∑ i : Fin 3,star (vT v i)*(H*ᵥw) (tRow i)))=_
  simp only [L,S,T,hM,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [add_assoc]
  congr 1
  unfold overlap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem bil_single {R : Type} [Fintype R] [DecidableEq R] (B : Matrix R R ℂ) (i j : R) :
    bil B (Pi.single i 1) (Pi.single j 1)=B i j := by
  unfold bil
  rw [Matrix.mulVec_single_one,Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_apply,hk]
  · simp

theorem bil_zero_first {R : Type} [Fintype R] (B : Matrix R R ℂ) (v : R→ℂ) :
    bil B 0 v=0 := by simp [bil]
theorem bil_zero_second {R : Type} [Fintype R] (B : Matrix R R ℂ) (u : R→ℂ) :
    bil B u 0=0 := by simp [bil]
theorem bil_add_first {R : Type} [Fintype R] (B : Matrix R R ℂ) (u v w : R→ℂ) :
    bil B (u+v) w=bil B u w+bil B v w := by
  simp only [bil,Pi.add_apply,star_add,add_mul,Finset.sum_add_distrib]
theorem bil_add_second {R : Type} [Fintype R] (B : Matrix R R ℂ) (u v w : R→ℂ) :
    bil B u (v+w)=bil B u v+bil B u w := by
  simp only [bil,Matrix.mulVec_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem bil_sub_first {R : Type} [Fintype R] (B : Matrix R R ℂ) (u v w : R→ℂ) :
    bil B (u-v) w=bil B u w-bil B v w := by
  simp only [bil,Pi.sub_apply,star_sub,sub_mul,Finset.sum_sub_distrib]
theorem bil_sub_second {R : Type} [Fintype R] (B : Matrix R R ℂ) (u v w : R→ℂ) :
    bil B u (v-w)=bil B u v-bil B u w := by
  simp only [bil,Matrix.mulVec_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem bil_smul_first {R : Type} [Fintype R] (B : Matrix R R ℂ) (c : ℂ) (u w : R→ℂ) :
    bil B (c • u) w=star c * bil B u w := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)
theorem bil_smul_second {R : Type} [Fintype R] (B : Matrix R R ℂ) (c : ℂ) (u w : R→ℂ) :
    bil B u (c • w)=c * bil B u w := by
  simp only [bil,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem literal_CD_cross_form {N : ℕ} (H G : Full N)
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N)
    (a s : Fin 5) (b w : Second N) :
    form H (cdm N s b) (cdm N a w)=form G (cdm N a b) (cdm N s w) := by
  have v := congrFun (congrFun eq (a,b)) (s,w)
  change ((CD N)ᴴ*H*CD N) (s,b) (a,w)=((CD N)ᴴ*G*CD N) (a,b) (s,w) at v
  rw [actual_matrix_form_eq,actual_matrix_form_eq] at v
  exact v

end PPTRank.CDChain

#print axioms PPTRank.CDChain.form_three_blocks
#print axioms PPTRank.CDChain.literal_CD_cross_form

