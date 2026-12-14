import Suite.RankV10CDEndForm

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500

local notation "u[" i "]" => ((Pi.single (i : Fin 3) (1:ℂ)) : Fin 3→ℂ)

private theorem cdm3 (N : ℕ) : cdm N (3:Fin 5)=cdSat N 1 1 := rfl
private theorem cdm4 (N : ℕ) : cdm N (4:Fin 5)=cdSat N 2 2 := rfl

private theorem readS10 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 1 none)=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT10 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 1 none)=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL10 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 1 none)=Pi.single f 1 := by
  funext i
  by_cases h : i=f
  · subst i
    simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
      Pi.single_apply,hf,show 1<N by omega]
  · have e : i.val≠0 := fun q=>h (Fin.ext (q.trans hf.symm))
    simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
      Pi.single_apply,h,e,hf,show 1<N by omega]

private theorem readS11 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 1 (secMid f))=u[0] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT11 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 1 (secMid f))=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readS30 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 3 none)=u[1] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT30 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 3 none)=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL30 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 3 none)=0 := by
  funext i
  simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,Pi.single_apply,hf]

private theorem readS31 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 3 (secMid f))=u[0]-u[1] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT31 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 3 (secMid f))=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL31 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 3 (secMid f))=0 := by
  funext i
  simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,Pi.single_apply,hf]

private theorem readS40 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 4 none)=(2:ℂ) • u[2] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT40 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 4 none)=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL40 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 4 none)=0 := by
  funext i
  simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,Pi.single_apply,hf]

private theorem readS41 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 4 (secMid f))=u[0]-u[2] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT41 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 4 (secMid f))=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL41 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 4 (secMid f))=0 := by
  funext i
  simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,Pi.single_apply,hf]

private theorem readS00 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 0 none)=u[0]+u[1]+u[2] := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT00 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 0 none)=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL00 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 0 none)=0 := by
  funext i
  simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,Pi.single_apply,hf]

private theorem readS01 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vS (cdm N 0 (secMid f))=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vS,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readT01 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vT (cdm N 0 (secMid f))=0 := by
  funext i
  fin_cases i <;> simp [cdm3,cdm4,vT,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
    Pi.single_apply,hf,show 1<N by omega,show 1≠N by omega]

private theorem readL01 {N : ℕ} (f : Fin N) (hf : f.val=0) (hN : 2≤N) :
    vL (cdm N 0 (secMid f))=Pi.single f 1 := by
  funext i
  by_cases h : i=f
  · subst i
    simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
      Pi.single_apply,hf,show 1<N by omega]
  · have e : i.val≠0 := fun q=>h (Fin.ext (q.trans hf.symm))
    simp [cdm3,cdm4,vL,cdm,cd0,cd1,cdSat,col0Start,col0Mid,axis,sRow,tRow,secMid,
      Pi.single_apply,h,e,hf,show 1<N by omega]

private theorem overlap_S_rewrite {N : ℕ} (v w : R N→ℂ) :
    overlap v w=∑ i,star (vL v i)*vL w i := rfl

private theorem unit_overlap {N : ℕ} (f : Fin N) :
    (∑ i : Fin N,star ((Pi.single f 1 : Fin N→ℂ) i)*(Pi.single f 1 : Fin N→ℂ) i)=1 := by
  rw [Finset.sum_eq_single f]
  · simp
  · intro i _ hi; simp [Pi.single_apply,hi]
  · simp

/-- The original CD satellite endpoint is forced to be the same
scalar as the entire middle chain, in both supported orientations. -/
theorem literal_CD_satellites_scalar {N : ℕ} (hN : 2≤N) (H G : Full N)
    (hH : H.IsHermitian) (hG : G.IsHermitian) (sH : Separated H) (sG : Separated G)
    (c : ℂ) (mH : mid H=c • (1:Mid N)) (mG : mid G=c • (1:Mid N))
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N) :
    sat H=c • (1:End) ∧ sat G=c • (1:End) := by
  let f : Fin N := ⟨0,by omega⟩
  have hf : f.val=0 := rfl
  have Q (a s : Fin 5) (b w : Second N) := literal_CD_cross_form H G eq a s b w
  simp only [form_three_blocks H hH sH c mH,form_three_blocks G hG sG c mG] at Q
  have E0 := Q 0 0 none none
  have E1 := Q 1 0 none (secMid f)
  have E2 := Q 3 0 none none
  have E3 := Q 0 3 none none
  have E4 := Q 1 3 none (secMid f)
  have E5 := Q 3 3 none none
  have E6 := Q 0 4 none none
  have E7 := Q 1 4 none (secMid f)
  have E8 := Q 3 4 none none
  have E9 := Q 0 3 none (secMid f)
  have E10 := Q 0 4 none (secMid f)
  have E11 := Q 0 1 (secMid f) none
  have E12 := Q 1 0 (secMid f) none
  have E13 := Q 1 1 (secMid f) (secMid f)
  have E14 := Q 1 3 (secMid f) none
  have E15 := Q 3 0 none (secMid f)
  have E16 := Q 3 1 none (secMid f)
  have E17 := Q 3 4 none (secMid f)
  simp only [overlap_S_rewrite,readS10 f hf hN,
    readT10 f hf hN,
    readL10 f hf hN,
    readS11 f hf hN,
    readT11 f hf hN,
    readS30 f hf hN,
    readT30 f hf hN,
    readL30 f hf hN,
    readS31 f hf hN,
    readT31 f hf hN,
    readL31 f hf hN,
    readS40 f hf hN,
    readT40 f hf hN,
    readL40 f hf hN,
    readS41 f hf hN,
    readT41 f hf hN,
    readL41 f hf hN,
    readS00 f hf hN,
    readT00 f hf hN,
    readL00 f hf hN,
    readS01 f hf hN,
    readT01 f hf hN,
    readL01 f hf hN,
    Pi.zero_apply,star_zero,mul_zero,zero_mul,Finset.sum_const_zero,unit_overlap,mul_one,
    bil_zero_first,bil_zero_second,bil_add_first,bil_add_second,bil_sub_first,bil_sub_second,
    bil_smul_first,bil_smul_second,bil_single,add_zero,zero_add,star_ofNat] at E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change sat H 0 0 = c * 1
      linear_combination E1 - E4 - (1 / 2 : ℂ) * E7
    · change sat H 0 1 = c * 0
      linear_combination E2 - E5 - (1 / 2 : ℂ) * E8 - E16
    · change sat H 0 2 = c * 0
      linear_combination -E1 - E2 + E4 + E5 + (1 / 2 : ℂ) * E7 + (1 / 2 : ℂ) * E8 + E11 + E16
    · change sat H 1 0 = c * 0
      linear_combination E4
    · change sat H 1 1 = c * 1
      linear_combination E1 - E2 + E5 - E7 + E8 - E15 + E17
    · change sat H 1 2 = c * 0
      linear_combination -E0 - E1 + E2 + 2 * E3 - E4 - E5 + (1 / 2 : ℂ) * E6 + E7 - E8 + E9 + E11 + E15 - E17
    · change sat H 2 0 = c * 0
      linear_combination (1 / 2 : ℂ) * E7
    · change sat H 2 1 = c * 0
      linear_combination E7 - (1 / 2 : ℂ) * E8 + E16 - E17
    · change sat H 2 2 = c * 1
      linear_combination -E0 + E3 + E6 - (3 / 2 : ℂ) * E7 + (1 / 2 : ℂ) * E8 + E10 + E11 - E16 + E17
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change sat G 0 0 = c * 1
      linear_combination E1 - E4 - (1 / 2 : ℂ) * E7 - E13
    · change sat G 0 1 = c * 0
      linear_combination -E14
    · change sat G 0 2 = c * 0
      linear_combination -E1 + E4 + (1 / 2 : ℂ) * E7 - E12 + E13 + E14
    · change sat G 1 0 = c * 0
      linear_combination -E16
    · change sat G 1 1 = c * 1
      linear_combination E1 - E2 - E7 + E8 - E15 + E17
    · change sat G 1 2 = c * 0
      linear_combination E7 - E8 + E16 - E17
    · change sat G 2 0 = c * 0
      linear_combination -E0 - E1 + E3 + E4 + (1 / 2 : ℂ) * E6 + (1 / 2 : ℂ) * E7 + E11 + E13 + E16
    · change sat G 2 1 = c * 0
      linear_combination -E0 - E1 + E2 + E3 + (1 / 2 : ℂ) * E6 + E7 - E8 + E9 + E11 + E14 + E15 - E17
    · change sat G 2 2 = c * 1
      linear_combination -E0 + E1 + E3 - E4 + (1 / 2 : ℂ) * E6 - (3 / 2 : ℂ) * E7 + E8 + E10 + E11 + E12 - E13 - E14 - E16 + E17

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_satellites_scalar

