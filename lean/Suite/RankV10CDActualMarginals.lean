import Suite.RankV10CDLiteralShape
import Suite.RankV10TilesMarginalFull
import Suite.GlueV12MarginalQ

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

noncomputable def cdGram (N : ℕ) : Matrix (In N) (In N) ℂ := (CD N)ᴴ*CD N

theorem cdGram_psd (N : ℕ) : (cdGram N).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (CD N)

theorem cd_left_slice_sum {N : ℕ} (x : Fin 5→ℂ) (b : Second N) (r : R N) :
    ((CD N)*ᵥ(leftSlice b*ᵥx)) r=∑ a : Fin 5,cdm N a b r*x a := by
  change (∑ p : In N, CD N r p*(leftSlice b*ᵥx) p)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [leftSlice_product,CD]
  rw [Finset.sum_eq_single b]
  · simp
  · intro s _ hs
    simp [Pi.single_apply,hs]
  · simp

theorem cd_right_slice_sum {N : ℕ} (y : Second N→ℂ) (a : Fin 5) (r : R N) :
    ((CD N)*ᵥ(rightSlice a*ᵥy)) r=∑ b : Second N,cdm N a b r*y b := by
  change (∑ p : In N, CD N r p*(rightSlice a*ᵥy) p)=_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [rightSlice_product,CD,Pi.single_eq_same,one_mul]
  · intro i _ hi
    simp [rightSlice_product,Pi.single_apply,hi]
  · simp

private theorem fin5_sum (f : Fin 5→ℂ) :
    (∑ i : Fin 5,f i)=f 0+f 1+f 2+f 3+f 4 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem cdm3 (N : ℕ) : cdm N (3:Fin 5)=cdSat N 1 1 := rfl
private theorem cdm4 (N : ℕ) : cdm N (4:Fin 5)=cdSat N 2 2 := rfl

theorem literal_cd_left_marginal_kernel_zero {N : ℕ} (hN : 2≤N) (x : Fin 5→ℂ)
    (h : (TilesEdge.firstMarginal (cdGram N))*ᵥx=0) : x=0 := by
  have h' : marginalL (cdGram N)*ᵥx=0 := h
  have H := (marginalL_kernel_iff (cdGram_psd N) x).mp h'
  have F (b : Second N) (r : R N) : (∑ a : Fin 5,cdm N a b r*x a)=0 := by
    have E := (Matrix.conjTranspose_mul_self_mulVec_eq_zero (CD N) (leftSlice b*ᵥx)).mp (H b)
    rw [←cd_left_slice_sum,E]
    rfl
  let f : Fin N := ⟨0,by omega⟩
  have l0 : cdm N 0 (secLast 0)=0 := cd0_tail_zero 0
  have l3 : cdm N 3 (secLast 0)=0 := rfl
  have l4 : cdm N 4 (secLast 0)=0 := rfl
  have x1 := F (secLast 0) (tRow 0)
  have x2 := F (secLast 0) (tRow 2)
  simp [fin5_sum,l0,l3,l4,tail_first,tail_third,axis,tRow,Pi.single_apply] at x1 x2
  have m0 := cd0_middle_basis f
  have m3 : cdm N 3 (secMid f)=axis (sRow 0)-axis (sRow 1) := by rfl
  have m4 : cdm N 4 (secMid f)=axis (sRow 0)-axis (sRow 2) := by rfl
  have x0 := F (secMid f) (.inl f)
  have x3 := F (secMid f) (sRow 1)
  have x4 := F (secMid f) (sRow 2)
  simp [fin5_sum,m0,m3,m4,x1,x2,axis,sRow,Pi.single_apply] at x0 x3 x4
  funext i
  fin_cases i <;> assumption

theorem literal_cd_right_marginal_kernel_zero {N : ℕ} (y : Second N→ℂ)
    (h : (TilesEdge.secondMarginal (cdGram N))*ᵥy=0) : y=0 := by
  have h' : marginalR (cdGram N)*ᵥy=0 := h
  have H := (marginalR_kernel_iff (cdGram_psd N) y).mp h'
  have F (a : Fin 5) (r : R N) : (∑ b : Second N,cdm N a b r*y b)=0 := by
    have E := (Matrix.conjTranspose_mul_self_mulVec_eq_zero (CD N) (rightSlice a*ᵥy)).mp (H a)
    rw [←cd_right_slice_sum,E]
    rfl
  have hnone : y none=0 := by
    have t := F 0 (sRow 0)
    simp [Fintype.sum_option,Fintype.sum_sum_type,cdm,cd0,col0Start,col0Mid,sRow,Pi.single_apply] at t
    exact t
  have hmid (j : Fin N) : y (secMid j)=0 := by
    have t := F 0 (.inl j)
    rw [Fintype.sum_option,Fintype.sum_sum_type] at t
    simp only [hnone,mul_zero,zero_add] at t
    have h (i : Fin N) : cdm N 0 (some (.inl i)) (.inl j)=
        ((Pi.single i 1 : Fin N→ℂ) j) := by
      change cdm N 0 (secMid i) (.inl j)=_
      rw [cd0_middle_basis]
      simp [axis,Pi.single_apply]
    have z (i : Fin 2) : cdm N 0 (some (.inr i)) (.inl j)=0 := congrFun (cd0_tail_zero i) _
    simp only [h,z,zero_mul,Finset.sum_const_zero,add_zero] at t
    rw [Finset.sum_eq_single j] at t
    · simpa only [Pi.single_eq_same,one_mul] using t
    · intro i _ hi
      simp [Pi.single_apply,Ne.symm hi]
    · simp
  have tail (i : Fin 2) : y (secLast i)=0 := by
    have t := F 1 (tRow i.castSucc)
    rw [Fintype.sum_option,Fintype.sum_sum_type] at t
    have M (j : Fin N) : y (some (.inl j))=0 := hmid j
    simp only [hnone,M,mul_zero,Finset.sum_const_zero,zero_add,Fin.sum_univ_two] at t
    fin_cases i
    · change cdm N 1 (secLast 0) (tRow 0) * y (secLast 0) +
          cdm N 1 (secLast 1) (tRow 0) * y (secLast 1)=0 at t
      simpa [tail_first,tail_second,axis,tRow,Pi.single_apply] using t
    · change cdm N 1 (secLast 0) (tRow 1) * y (secLast 0) +
          cdm N 1 (secLast 1) (tRow 1) * y (secLast 1)=0 at t
      simpa [tail_first,tail_second,axis,tRow,Pi.single_apply] using t
  funext b
  rcases b with _|(i|i)
  · exact hnone
  · exact hmid i
  · exact tail i

private theorem rank_from_trivial_kernel {J : Type} [Fintype J] (X : Matrix J J ℂ)
    (h : ∀ x,X*ᵥx=0→x=0) : X.rank=Fintype.card J := by
  have hk : LinearMap.ker X.mulVecLin=⊥ := by
    refine le_antisymm (fun x hx=>?_) bot_le
    rw [Submodule.mem_bot]
    exact h x hx
  have hh := X.mulVecLin.finrank_range_add_finrank_ker
  rwa [hk,finrank_bot,Nat.add_zero,Module.finrank_fintype_fun_eq_card] at hh

/-- The arbitrary-size CD family has actual marginal ranks (5,n),
not merely ambient Hilbert-space dimensions. -/
theorem literal_CD_marginal_ranks {N : ℕ} (hN : 2≤N) :
    (TilesEdge.firstMarginal (cdGram N)).rank=5 ∧
    (TilesEdge.secondMarginal (cdGram N)).rank=N+3 := by
  have A := rank_from_trivial_kernel _ (literal_cd_left_marginal_kernel_zero hN)
  have B := rank_from_trivial_kernel _ (literal_cd_right_marginal_kernel_zero (N:=N))
  simp only [Fintype.card_fin] at A
  simp only [Second,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] at B
  exact ⟨A,B⟩

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_marginal_ranks

