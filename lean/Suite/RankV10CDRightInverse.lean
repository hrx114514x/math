import Suite.RankV10CDLiteralShape

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1400000

theorem literal_cd_column_basis_range {N : ℕ} (hN : 2≤N) :
    ∀ r : R N, axis r ∈ LinearMap.range (CD N).mulVecLin := by
  let Q := LinearMap.range (CD N).mulVecLin
  have mem (a : Fin 5) (b : Second N) : cdm N a b∈Q := by
    refine ⟨Pi.single (a,b) 1,?_⟩
    change (CD N)*ᵥPi.single (a,b) 1=cdm N a b
    rw [Matrix.mulVec_single_one]
    rfl
  have s1 : axis (sRow 1 : R N)∈Q := by simpa only [sat_one] using mem 3 none
  have s2 : axis (sRow 2 : R N)∈Q := by
    have h := Q.smul_mem ((2:ℂ)⁻¹) (mem 4 none)
    rw [sat_two,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul] at h
    exact h
  let f : Fin N := ⟨0,by omega⟩
  have s0 : axis (sRow 0 : R N)∈Q := by
    have h := Q.add_mem (mem 3 (secMid f)) (mem 3 none)
    rwa [sat_zero_add f rfl] at h
  have t0 : axis (tRow 0 : R N)∈Q := by simpa only [tail_first] using mem 1 (secLast 0)
  have t1 : axis (tRow 1 : R N)∈Q := by simpa only [tail_second] using mem 1 (secLast 1)
  have t2 : axis (tRow 2 : R N)∈Q := by simpa only [tail_third] using mem 2 (secLast 0)
  rintro (i|s|t)
  · simpa only [cd0_middle_basis] using mem 0 (secMid i)
  · fin_cases s <;> assumption
  · fin_cases t <;> assumption

/-- The arbitrary-n literal CD Gram factor is onto: the six fixed
endpoint axes and all middle axes are actual column combinations. -/
theorem literal_cd_has_right_inverse {N : ℕ} (hN : 2≤N) :
    ∃ D : Matrix (In N) (R N) ℂ, CD N*D=1 := by
  classical
  choose v hv using literal_cd_column_basis_range hN
  let D : Matrix (In N) (R N) ℂ := fun p i=>v i p
  refine ⟨D,?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv j) i
  change ((CD N)*D) i j=(Pi.single j (1:ℂ) : R N→ℂ) i at h
  simpa only [Pi.single_apply,Matrix.one_apply] using h

theorem literal_CD_gram_rank {N : ℕ} (hN : 2≤N) :
    ((CD N)ᴴ*CD N).rank=N+6 := by
  obtain ⟨D,H⟩ := literal_cd_has_right_inverse hN
  have low := Matrix.rank_mul_le_left (CD N) D
  rw [H,Matrix.rank_one] at low
  have up := Matrix.rank_le_card_height (CD N)
  rw [Matrix.rank_conjTranspose_mul_self]
  have e := le_antisymm up low
  simpa only [R,Fintype.card_sum,Fintype.card_fin] using e

end PPTRank.CDChain
#print axioms PPTRank.CDChain.literal_cd_has_right_inverse

#print axioms PPTRank.CDChain.literal_CD_gram_rank

