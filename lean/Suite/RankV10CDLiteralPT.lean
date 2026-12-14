import Suite.RankV10CDPaddedLiteral
import Suite.RankV10CDActualMarginals

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

noncomputable def paddedPair (N : ℕ) (hN : 2≤N) (a b : Fin 5) : BMat N :=
  (cdTop N hN a)ᵀ * cdTop N hN b +
    out (cdExtraS N hN a 0) (cdExtraS N hN b 0) +
    out (cdExtraS N hN a 1) (cdExtraS N hN b 1) +
    out (cdExtraT N a 0) (cdExtraT N b 0) +
    out (cdExtraT N a 1) (cdExtraT N b 1) +
    out (cdExtraT N a 2) (cdExtraT N b 2)

theorem paddedPair_transpose (N : ℕ) (hN : 2≤N) (a b : Fin 5) :
    (paddedPair N hN a b)ᵀ=paddedPair N hN b a := by
  simp only [paddedPair,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,out_transpose]

private theorem coreProj_transpose (N : ℕ) : (coreProj N)ᵀ=coreProj N := by
  rw [coreProj,Matrix.diagonal_transpose]

private theorem coreProj_mul_path (N : ℕ) : coreProj N*cdPath N=cdPath N := by
  apply Matrix.ext
  intro i j
  rw [coreProj,Matrix.diagonal_mul]
  by_cases h : cdIndex i≤N <;> simp [cdPath,h]

private theorem coreProj_mul_bAxis {N : ℕ} (p : Second N) (hp : cdIndex p≤N) :
    coreProj N*ᵥbAxis p=bAxis p := by
  rw [coreProj,bAxis,Matrix.diagonal_mulVec_single]
  simp [hp]

private theorem coreProj_mul_out {N : ℕ} (p : Second N) (hp : cdIndex p≤N) (v : Second N→ℂ) :
    coreProj N*out (bAxis p) v=out (bAxis p) v := by rw [mul_out,coreProj_mul_bAxis p hp]

private theorem coreProj_mul_modified (N : ℕ) : coreProj N*cdModified N=cdModified N := by
  have e : cdIndex (eP N)≤N := by simp
  have p : cdIndex (pP N)≤N := by simp
  simp only [cdModified,Matrix.mul_sub,coreProj_mul_path,coreProj_mul_out _ e,coreProj_mul_out _ p]

private theorem cdModified_mul_z {N : ℕ} (hN : 2≤N) :
    cdModified N*ᵥbAxis (zP N)=bAxis (fP N hN) := by
  rw [←cdPath_mul_z hN]
  simp only [bAxis,Matrix.mulVec_single_one]
  funext i
  simp [cdModified,Matrix.transpose_apply,Matrix.sub_apply,out,bAxis_at,show 0≠N by omega,
    show 0≠N-1 by omega]

private theorem out_first_square {N : ℕ} (hN : 2≤N) :
    (out (bAxis (zP N)) (bAxis (fP N hN)))ᵀ *
      out (bAxis (zP N)) (bAxis (fP N hN)) =
    out (bAxis (fP N hN)) (bAxis (fP N hN)) := by
  rw [out_transpose,out_mul,out_transpose]
  have H : out (bAxis (fP N hN)) (bAxis (zP N))*ᵥbAxis (zP N)=bAxis (fP N hN) := by
    simp only [bAxis,Matrix.mulVec_single_one]
    funext i
    simp [out,Pi.single_apply]
  rw [H]

private theorem P0 {N : ℕ} (hN : 2≤N) : cdTop N hN (0:Fin 5)=coreProj N := rfl
private theorem P1 {N : ℕ} (hN : 2≤N) : cdTop N hN (1:Fin 5)=cdModified N := rfl
private theorem P2 {N : ℕ} (hN : 2≤N) : cdTop N hN (2:Fin 5)=cdPath N := rfl
private theorem P3 {N : ℕ} (hN : 2≤N) : cdTop N hN (3:Fin 5)=
  out (bAxis (zP N)) (bAxis (fP N hN)) := rfl
private theorem P4 {N : ℕ} (hN : 2≤N) : cdTop N hN (4:Fin 5)=
  out (bAxis (zP N)) (bAxis (fP N hN)) := rfl

private theorem out_zero_left {B : Type} (v : B→ℂ) : out 0 v=0 := by ext i j; simp [out]
private theorem out_zero_right {B : Type} (v : B→ℂ) : out v 0=0 := by ext i j; simp [out]

private theorem S00 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (0:Fin 5) 0=bAxis (zP N) := rfl
private theorem S01 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (0:Fin 5) 1=bAxis (zP N) := rfl
private theorem T00 (N : ℕ) :
    cdExtraT N (0:Fin 5) 0=0 := rfl
private theorem T01 (N : ℕ) :
    cdExtraT N (0:Fin 5) 1=0 := rfl
private theorem T02 (N : ℕ) :
    cdExtraT N (0:Fin 5) 2=0 := rfl
private theorem S10 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (1:Fin 5) 0=0 := rfl
private theorem S11 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (1:Fin 5) 1=0 := rfl
private theorem T10 (N : ℕ) :
    cdExtraT N (1:Fin 5) 0=bAxis (t0 N) := rfl
private theorem T11 (N : ℕ) :
    cdExtraT N (1:Fin 5) 1=bAxis (t1 N) := rfl
private theorem T12 (N : ℕ) :
    cdExtraT N (1:Fin 5) 2=bAxis (eP N) := rfl
private theorem S20 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (2:Fin 5) 0=0 := rfl
private theorem S21 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (2:Fin 5) 1=0 := rfl
private theorem T20 (N : ℕ) :
    cdExtraT N (2:Fin 5) 0=bAxis (eP N) := rfl
private theorem T21 (N : ℕ) :
    cdExtraT N (2:Fin 5) 1=bAxis (eP N)+bAxis (t1 N) := rfl
private theorem T22 (N : ℕ) :
    cdExtraT N (2:Fin 5) 2=bAxis (sP N)+bAxis (pP N)+bAxis (t0 N)+bAxis (t1 N) := rfl
private theorem S30 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (3:Fin 5) 0=bAxis (zP N)-bAxis (fP N hN) := rfl
private theorem S31 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (3:Fin 5) 1=0 := rfl
private theorem T30 (N : ℕ) :
    cdExtraT N (3:Fin 5) 0=0 := rfl
private theorem T31 (N : ℕ) :
    cdExtraT N (3:Fin 5) 1=0 := rfl
private theorem T32 (N : ℕ) :
    cdExtraT N (3:Fin 5) 2=0 := rfl
private theorem S40 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (4:Fin 5) 0=0 := rfl
private theorem S41 {N : ℕ} (hN : 2≤N) :
    cdExtraS N hN (4:Fin 5) 1=(2:ℂ) • bAxis (zP N)-bAxis (fP N hN) := rfl
private theorem T40 (N : ℕ) :
    cdExtraT N (4:Fin 5) 0=0 := rfl
private theorem T41 (N : ℕ) :
    cdExtraT N (4:Fin 5) 1=0 := rfl
private theorem T42 (N : ℕ) :
    cdExtraT N (4:Fin 5) 2=0 := rfl

private theorem pp01 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 0 1=(cdModified N) := by
  simp only [paddedPair,P0,P1,S00,S01,S10,S11,T00,T01,T02,T10,T11,T12,out_zero_left,out_zero_right,add_zero]
  rw [coreProj_transpose]
  exact coreProj_mul_modified N

private theorem pp02 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 0 2=(cdPath N) := by
  simp only [paddedPair,P0,P2,S00,S01,S20,S21,T00,T01,T02,T20,T21,T22,out_zero_left,out_zero_right,add_zero]
  rw [coreProj_transpose]
  exact coreProj_mul_path N

private theorem pp03 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 0 3=(out (bAxis (zP N)) (bAxis (zP N))) := by
  simp only [paddedPair,P0,P3,S00,S01,S30,S31,T00,T01,T02,T30,T31,T32,out_zero_left,out_zero_right,add_zero]
  rw [coreProj_transpose]
  rw [coreProj_mul_out (zP N) (by simp)]
  simp only [out_sub_right,out_smul_right]
  abel

private theorem pp04 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 0 4=((2:ℂ) • out (bAxis (zP N)) (bAxis (zP N))) := by
  simp only [paddedPair,P0,P4,S00,S01,S40,S41,T00,T01,T02,T40,T41,T42,out_zero_left,out_zero_right,add_zero]
  rw [coreProj_transpose]
  rw [coreProj_mul_out (zP N) (by simp)]
  simp only [out_sub_right,out_smul_right]
  abel

private theorem pp12 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 1 2=(cdPath N*cdPath N-out (bAxis (eP N)) (bAxis (eP N))-out (bAxis (pP N)) (bAxis (pP N))+
        (out (bAxis (t0 N)) (bAxis (eP N))+out (bAxis (eP N)) (bAxis (t0 N))+
          out (bAxis (t1 N)) (bAxis (eP N))+out (bAxis (eP N)) (bAxis (t1 N))+
          out (bAxis (t1 N)) (bAxis (t1 N)))) := by
  simp only [paddedPair,P1,P2,S10,S11,S20,S21,T10,T11,T12,T20,T21,T22,out_zero_left,out_zero_right,add_zero]
  rw [show (cdModified N)ᵀ*cdPath N + out (bAxis (t0 N)) (bAxis (eP N)) +
      out (bAxis (t1 N)) (bAxis (eP N)+bAxis (t1 N)) +
      out (bAxis (eP N)) (bAxis (sP N)+bAxis (pP N)+bAxis (t0 N)+bAxis (t1 N)) =
      (cdModified N)ᵀ*cdPath N +
      (out (bAxis (t0 N)) (bAxis (eP N)) +
      out (bAxis (t1 N)) (bAxis (eP N)+bAxis (t1 N)) +
      out (bAxis (eP N)) (bAxis (sP N)+bAxis (pP N)+bAxis (t0 N)+bAxis (t1 N))) by abel]
  exact cd_hard_pair_padding hN

private theorem pp13 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 1 3=(out (bAxis (fP N hN)) (bAxis (fP N hN))) := by
  simp only [paddedPair,P1,P3,S10,S11,S30,S31,T10,T11,T12,T30,T31,T32,out_zero_left,out_zero_right,add_zero]
  rw [cdModified_transpose,mul_out,cdModified_mul_z hN]

private theorem pp14 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 1 4=(out (bAxis (fP N hN)) (bAxis (fP N hN))) := by
  simp only [paddedPair,P1,P4,S10,S11,S40,S41,T10,T11,T12,T40,T41,T42,out_zero_left,out_zero_right,add_zero]
  rw [cdModified_transpose,mul_out,cdModified_mul_z hN]

private theorem pp23 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 2 3=(out (bAxis (fP N hN)) (bAxis (fP N hN))) := by
  simp only [paddedPair,P2,P3,S20,S21,S30,S31,T20,T21,T22,T30,T31,T32,out_zero_left,out_zero_right,add_zero]
  rw [cdPath_transpose,mul_out,cdPath_mul_z hN]

private theorem pp24 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 2 4=(out (bAxis (fP N hN)) (bAxis (fP N hN))) := by
  simp only [paddedPair,P2,P4,S20,S21,S40,S41,T20,T21,T22,T40,T41,T42,out_zero_left,out_zero_right,add_zero]
  rw [cdPath_transpose,mul_out,cdPath_mul_z hN]

private theorem pp34 {N : ℕ} (hN : 2≤N) :
    paddedPair N hN 3 4=(out (bAxis (fP N hN)) (bAxis (fP N hN))) := by
  simp only [paddedPair,P3,P4,S30,S31,S40,S41,T30,T31,T32,T40,T41,T42,out_zero_left,out_zero_right,add_zero]
  exact out_first_square hN

theorem paddedPair_symmetric {N : ℕ} (hN : 2≤N) (a b : Fin 5) :
    (paddedPair N hN a b)ᵀ=paddedPair N hN a b := by
  fin_cases a <;> fin_cases b
  · change (paddedPair N hN 0 0)ᵀ=paddedPair N hN 0 0
    exact paddedPair_transpose N hN 0 0
  · change (paddedPair N hN 0 1)ᵀ=paddedPair N hN 0 1
    rw [pp01 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 0 2)ᵀ=paddedPair N hN 0 2
    rw [pp02 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 0 3)ᵀ=paddedPair N hN 0 3
    rw [pp03 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 0 4)ᵀ=paddedPair N hN 0 4
    rw [pp04 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 1 0)ᵀ=paddedPair N hN 1 0
    have H := paddedPair_transpose N hN 0 1
    rw [pp01 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 1 1)ᵀ=paddedPair N hN 1 1
    exact paddedPair_transpose N hN 1 1
  · change (paddedPair N hN 1 2)ᵀ=paddedPair N hN 1 2
    rw [pp12 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 1 3)ᵀ=paddedPair N hN 1 3
    rw [pp13 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 1 4)ᵀ=paddedPair N hN 1 4
    rw [pp14 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 2 0)ᵀ=paddedPair N hN 2 0
    have H := paddedPair_transpose N hN 0 2
    rw [pp02 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 2 1)ᵀ=paddedPair N hN 2 1
    have H := paddedPair_transpose N hN 1 2
    rw [pp12 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 2 2)ᵀ=paddedPair N hN 2 2
    exact paddedPair_transpose N hN 2 2
  · change (paddedPair N hN 2 3)ᵀ=paddedPair N hN 2 3
    rw [pp23 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 2 4)ᵀ=paddedPair N hN 2 4
    rw [pp24 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 3 0)ᵀ=paddedPair N hN 3 0
    have H := paddedPair_transpose N hN 0 3
    rw [pp03 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 3 1)ᵀ=paddedPair N hN 3 1
    have H := paddedPair_transpose N hN 1 3
    rw [pp13 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 3 2)ᵀ=paddedPair N hN 3 2
    have H := paddedPair_transpose N hN 2 3
    rw [pp23 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 3 3)ᵀ=paddedPair N hN 3 3
    exact paddedPair_transpose N hN 3 3
  · change (paddedPair N hN 3 4)ᵀ=paddedPair N hN 3 4
    rw [pp34 hN]
    simp only [out_transpose,cdPath_transpose,cdModified_transpose,Matrix.transpose_mul,
      Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 4 0)ᵀ=paddedPair N hN 4 0
    have H := paddedPair_transpose N hN 0 4
    rw [pp04 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 4 1)ᵀ=paddedPair N hN 4 1
    have H := paddedPair_transpose N hN 1 4
    rw [pp14 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 4 2)ᵀ=paddedPair N hN 4 2
    have H := paddedPair_transpose N hN 2 4
    rw [pp24 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 4 3)ᵀ=paddedPair N hN 4 3
    have H := paddedPair_transpose N hN 3 4
    rw [pp34 hN] at H
    rw [←H]
    simp only [Matrix.transpose_transpose,out_transpose,cdPath_transpose,cdModified_transpose,
      Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul]
    try abel
  · change (paddedPair N hN 4 4)ᵀ=paddedPair N hN 4 4
    exact paddedPair_transpose N hN 4 4

private theorem top_tail_zero {N : ℕ} (hN : 2≤N) (a : Fin 5) (i : Fin 2) (b : Second N) :
    cdTop N hN a (secLast i) b=0 := by
  have A : cdIndex (secLast (N:=N) i)=N+1+i.val := rfl
  have O : ¬N+1+i.val≤N := by omega
  have E : N+1+i.val≠N := by omega
  have P : N+1+i.val≠N-1 := by omega
  have Z : N+1+i.val≠0 := by omega
  fin_cases a
  · change coreProj N (secLast i) b=0
    simp [coreProj,Matrix.diagonal_apply,A,O]
  · change cdModified N (secLast i) b=0
    simp [cdModified,Matrix.sub_apply,cdPath,A,O,E,P,out,bAxis_at]
  · change cdPath N (secLast i) b=0
    simp [cdPath,A,O]
  · change out (bAxis (zP N)) (bAxis (fP N hN)) (secLast i) b=0
    simp [out,bAxis_at,A,Z]
  · change out (bAxis (zP N)) (bAxis (fP N hN)) (secLast i) b=0
    simp [out,bAxis_at,A,Z]

theorem cd_actual_gram_pair {N : ℕ} (hN : 2≤N) (a s : Fin 5) (b w : Second N) :
    cdGram N (a,b) (s,w)=paddedPair N hN a s b w := by
  change (∑ r : R N,star (cdm N a b r)*cdm N s w r)=_
  simp only [literal_cd_columns_real]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have S : (∑ r : Fin 3,cdm N a b (sRow r)*cdm N s w (sRow r)) =
      cdm N a b (sRow 0)*cdm N s w (sRow 0) +
      ∑ i : Fin 2,cdm N a b (sRow i.succ)*cdm N s w (sRow i.succ) :=
    Fin.sum_univ_succ (n:=2) (fun r : Fin 3=>cdm N a b (sRow r)*cdm N s w (sRow r))
  change (∑ i : Fin N,cdm N a b (.inl i)*cdm N s w (.inl i))+
    ((∑ r : Fin 3,cdm N a b (sRow r)*cdm N s w (sRow r))+
     (∑ r : Fin 3,cdm N a b (tRow r)*cdm N s w (tRow r)))=_
  rw [S]
  simp only [cd_literal_top_start hN,cd_literal_top_mid hN,cd_literal_satellite_rows hN,cd_literal_tail_rows hN]
  have Z (i : Fin 2) (c : Fin 5) (q : Second N) :
      cdTop N hN c (some (.inr i)) q=0 := top_tail_zero hN c i q
  simp only [paddedPair,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,out,
    Fintype.sum_option,Fintype.sum_sum_type,top_tail_zero hN,Z,mul_zero,Finset.sum_const_zero,add_zero,
    Fin.sum_univ_two,Fin.sum_univ_three,secMid,secLast]
  ring

/-- The literal CD Example 56 family with first dimension five is
partial-first-transpose invariant, at every n=N+3≥5. -/
theorem literal_CD_is_pt_invariant {N : ℕ} (hN : 2≤N) :
    partialFirst (cdGram N)=cdGram N := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨s,w⟩
  change cdGram N (s,b) (a,w)=cdGram N (a,b) (s,w)
  rw [cd_actual_gram_pair hN,cd_actual_gram_pair hN]
  have h : paddedPair N hN s a=paddedPair N hN a s :=
    (paddedPair_transpose N hN a s).symm.trans (paddedPair_symmetric hN a s)
  rw [h]

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_is_pt_invariant
