import Suite.RankV10CDPaddedPath

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

def cdTop (N : ℕ) (hN : 2≤N) (a : Fin 5) : BMat N :=
  if a=0 then coreProj N else if a=1 then cdModified N else if a=2 then cdPath N
    else out (bAxis (zP N)) (bAxis (fP N hN))

def cdExtraS (N : ℕ) (hN : 2≤N) (a : Fin 5) (r : Fin 2) : Second N→ℂ :=
  if a=0 then bAxis (zP N)
  else if a=3 ∧ r=0 then bAxis (zP N)-bAxis (fP N hN)
  else if a=4 ∧ r=1 then (2:ℂ) • bAxis (zP N)-bAxis (fP N hN)
  else 0

def cdExtraT (N : ℕ) (a : Fin 5) (r : Fin 3) : Second N→ℂ :=
  if a=1 then ![bAxis (t0 N),bAxis (t1 N),bAxis (eP N)] r
  else if a=2 then ![bAxis (eP N),bAxis (eP N)+bAxis (t1 N),
    bAxis (sP N)+bAxis (pP N)+bAxis (t0 N)+bAxis (t1 N)] r
  else 0

private theorem mid_idx {N : ℕ} (i : Fin N) : cdIndex (secMid i)=i.val+1 := rfl
private theorem last_idx {N : ℕ} (i : Fin 2) : cdIndex (secLast (N:=N) i)=N+1+i.val := rfl

private theorem cdm0 (N : ℕ) : cdm N (0:Fin 5)=cd0 N := rfl
private theorem cdm1 (N : ℕ) : cdm N (1:Fin 5)=cd1 N := rfl
private theorem cdm2 (N : ℕ) : cdm N (2:Fin 5)=cd2 N := rfl
private theorem cdm3 (N : ℕ) : cdm N (3:Fin 5)=cdSat N 1 1 := rfl
private theorem cdm4 (N : ℕ) : cdm N (4:Fin 5)=cdSat N 2 2 := rfl

private theorem cdTop0 {N : ℕ} (hN : 2≤N) : cdTop N hN (0:Fin 5)=coreProj N := rfl
private theorem cdTop1 {N : ℕ} (hN : 2≤N) : cdTop N hN (1:Fin 5)=cdModified N := rfl
private theorem cdTop2 {N : ℕ} (hN : 2≤N) : cdTop N hN (2:Fin 5)=cdPath N := rfl
private theorem cdTop3 {N : ℕ} (hN : 2≤N) : cdTop N hN (3:Fin 5)=
    out (bAxis (zP N)) (bAxis (fP N hN)) := rfl
private theorem cdTop4 {N : ℕ} (hN : 2≤N) : cdTop N hN (4:Fin 5)=
    out (bAxis (zP N)) (bAxis (fP N hN)) := rfl

private theorem none_idx (N : ℕ) : cdIndex (none : Second N)=0 := rfl
private theorem inl_idx {N : ℕ} (i : Fin N) : cdIndex ((some (.inl i)):Second N)=i.val+1 := rfl
private theorem inr_idx {N : ℕ} (i : Fin 2) : cdIndex ((some (.inr i)):Second N)=N+1+i.val := rfl

private theorem cdm0_core_proj {N : ℕ} (b : Second N) (i : Fin N) :
    cd0 N b (.inl i)=coreProj N (secMid i) b := by
  cases b with
  | none => simp [coreProj,Matrix.diagonal_apply,secMid,cd0,col0Start]
  | some b =>
    cases b with
    | inl j =>
      have h : i.val+1≤N := by omega
      simp [coreProj,Matrix.diagonal_apply,secMid,mid_idx,last_idx,none_idx,inl_idx,inr_idx,cd0,col0Mid,Pi.single_apply,h]
    | inr j => simp [coreProj,Matrix.diagonal_apply,secMid,cd0]

private theorem cdm1_padded_mid {N : ℕ} (hN : 2≤N) (b : Second N) (i : Fin N) :
    cd1 N b (.inl i)=cdModified N (secMid i) b := by
  have I : i.val+1≤N := by omega
  cases b with
  | none =>
    change cd1 N none (.inl i)=cdModified N (secMid i) none
    simp [cdModified,cd1,Matrix.sub_apply,cdPath,out,bAxis_at,mid_idx,none_idx,hN,I,
      show 1<N by omega,show 0≠N by omega,show 0≠N-1 by omega]
  | some b =>
    cases b with
    | inr j =>
      change cd1 N (secLast j) (.inl i)=cdModified N (secMid i) (secLast j)
      have J : ¬N+1+j.val≤N := by omega
      have J1 : N+1+j.val≠N := by omega
      have J2 : N+1+j.val≠N-1 := by omega
      simp [cdModified,cd1,secLast,axis,tRow,Pi.single_apply,Matrix.sub_apply,cdPath,
        out,bAxis_at,mid_idx,last_idx,none_idx,inl_idx,inr_idx,mid_idx,show i.val+1≤N by omega,J,J1,J2]
    | inl j =>
      change cd1 N (secMid j) (.inl i)=cdModified N (secMid i) (secMid j)
      have J : j.val+1≤N := by omega
      simp only [cdModified,cd1,secMid,Matrix.sub_apply,cdPath,out,bAxis_at,mid_idx,last_idx,none_idx,inl_idx,inr_idx,mid_idx,
        eP_idx,pP_idx,I,J,true_and,path,Fin.ext_iff]
      split_ifs <;> first | omega | norm_num

private theorem cdm2_padded_mid {N : ℕ} (hN : 2≤N) (b : Second N) (i : Fin N) :
    cd2 N b (.inl i)=cdPath N (secMid i) b := by
  have I : i.val+1≤N := by omega
  cases b with
  | none => simp [cd2,col2Start,e,cdPath,mid_idx,last_idx,none_idx,inl_idx,inr_idx,secMid,I]
  | some b =>
    cases b with
    | inl j =>
      have J : j.val+1≤N := by omega
      simp [cd2,col2Mid,path,cdPath,mid_idx,last_idx,none_idx,inl_idx,inr_idx,secMid,I,J]
    | inr j => simp [cd2,cdPath,mid_idx,last_idx,none_idx,inl_idx,inr_idx,secMid,show ¬N+1+j.val≤N by omega]

theorem cd_literal_top_mid {N : ℕ} (hN : 2≤N) (a : Fin 5) (b : Second N) (i : Fin N) :
    cdm N a b (.inl i)=cdTop N hN a (secMid i) b := by
  fin_cases a
  · change cdm N 0 b (.inl i)=cdTop N hN 0 (secMid i) b
    rw [cdm0,cdTop0]; exact cdm0_core_proj b i
  · change cdm N 1 b (.inl i)=cdTop N hN 1 (secMid i) b
    rw [cdm1,cdTop1]; exact cdm1_padded_mid hN b i
  · change cdm N 2 b (.inl i)=cdTop N hN 2 (secMid i) b
    rw [cdm2,cdTop2]; exact cdm2_padded_mid hN b i
  · change cdm N 3 b (.inl i)=cdTop N hN 3 (secMid i) b
    rw [cdm3,cdTop3]
    cases b with
    | none => simp [cdSat,out,axis,bAxis_at,sRow,mid_idx,Pi.single_apply]
    | some b => cases b <;> simp [cdSat,out,axis,bAxis_at,sRow,mid_idx,Pi.single_apply] <;>
      split_ifs <;> simp [Pi.sub_apply,Pi.single_apply]
  · change cdm N 4 b (.inl i)=cdTop N hN 4 (secMid i) b
    rw [cdm4,cdTop4]
    cases b with
    | none => simp [cdSat,out,axis,bAxis_at,sRow,mid_idx,Pi.single_apply]
    | some b => cases b <;> simp [cdSat,out,axis,bAxis_at,sRow,mid_idx,Pi.single_apply] <;>
      split_ifs <;> simp [Pi.sub_apply,Pi.single_apply]

theorem cd_literal_top_start {N : ℕ} (hN : 2≤N) (a : Fin 5) (b : Second N) :
    cdm N a b (sRow 0)=cdTop N hN a none b := by
  have HN : 1<N := by omega
  fin_cases a
  · change cdm N 0 b (sRow 0)=cdTop N hN 0 none b
    rw [cdm0,cdTop0]
    rcases b with _|(j|j) <;> simp [cd0,col0Start,col0Mid,sRow,coreProj,Matrix.diagonal_apply,mid_idx,last_idx,none_idx,inl_idx,inr_idx,Pi.single_apply]
  · change cdm N 1 b (sRow 0)=cdTop N hN 1 none b
    rw [cdm1,cdTop1]
    rcases b with _|(j|j) <;>
      simp [cd1,axis,sRow,tRow,Pi.single_apply,cdModified,Matrix.sub_apply,cdPath,out,bAxis_at,
        mid_idx,last_idx,none_idx,inl_idx,inr_idx,show 0≠N by omega,show 0≠N-1 by omega,HN] <;> (try split_ifs) <;> (try simp_all [Pi.sub_apply,Pi.single_apply]) <;> omega
  · change cdm N 2 b (sRow 0)=cdTop N hN 2 none b
    rw [cdm2,cdTop2]
    rcases b with _|(j|j) <;>
      simp [cd2,col2Start,col2Mid,sRow,cdPath,mid_idx,last_idx,none_idx,inl_idx,inr_idx] <;> (try split_ifs) <;> (try simp_all [Pi.sub_apply,Pi.single_apply]) <;> omega
  · change cdm N 3 b (sRow 0)=cdTop N hN 3 none b
    rw [cdm3,cdTop3]
    rcases b with _|(j|j) <;>
      simp [cdSat,sRow,axis,Pi.single_apply,out,bAxis_at,mid_idx,last_idx,none_idx,inl_idx,inr_idx] <;> (try split_ifs) <;> (try simp_all [Pi.sub_apply,Pi.single_apply]) <;> omega
  · change cdm N 4 b (sRow 0)=cdTop N hN 4 none b
    rw [cdm4,cdTop4]
    rcases b with _|(j|j) <;>
      simp [cdSat,sRow,axis,Pi.single_apply,out,bAxis_at,mid_idx,last_idx,none_idx,inl_idx,inr_idx] <;> (try split_ifs) <;> (try simp_all [Pi.sub_apply,Pi.single_apply]) <;> omega

theorem cd_literal_satellite_rows {N : ℕ} (hN : 2≤N) (a : Fin 5) (b : Second N) (r : Fin 2) :
    cdm N a b (sRow r.succ)=cdExtraS N hN a r b := by
  fin_cases a <;> fin_cases r <;> rcases b with _|(j|j) <;>
    simp [cdm0,cdm1,cdm2,cdm3,cdm4,cdExtraS,cd0,cd1,cd2,cdSat,col0Start,col0Mid,col2Start,
      col2Mid,sRow,axis,tRow,Pi.single_apply,bAxis_at,mid_idx,last_idx,none_idx,inl_idx,inr_idx,
      show (3:Fin 5)≠0 by decide,show (4:Fin 5)≠0 by decide,
      show (4:Fin 5)≠3 by decide] <;>
    (try split_ifs) <;> (try simp [Pi.sub_apply,Pi.single_apply]) <;> omega

theorem cd_literal_tail_rows {N : ℕ} (hN : 2≤N) (a : Fin 5) (b : Second N) (r : Fin 3) :
    cdm N a b (tRow r)=cdExtraT N a r b := by
  rcases b with _|(j|j)
  · fin_cases a <;> fin_cases r <;>
      simp [cdm0,cdm1,cdm2,cdm3,cdm4,cdExtraT,cd0,cd1,cd2,cdSat,col0Start,col0Mid,col2Start,
      col2Mid,axis,sRow,tRow,literalTailStart,literalTailMid,bAxis_at,Pi.single_apply,mid_idx,last_idx,none_idx,inl_idx,inr_idx,
      show (3:Fin 5)≠1 by decide,show (3:Fin 5)≠2 by decide,
      show (4:Fin 5)≠1 by decide,show (4:Fin 5)≠2 by decide] <;>
      (try split_ifs) <;>
      (try simp_all [Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,Pi.single_apply,Fin.ext_iff,Fin.coe_castLE]) <;>
      (first | rfl | omega | ring)

  · fin_cases a <;> fin_cases r <;>
      simp [cdm0,cdm1,cdm2,cdm3,cdm4,cdExtraT,cd0,cd1,cd2,cdSat,col0Start,col0Mid,col2Start,
      col2Mid,axis,sRow,tRow,literalTailStart,literalTailMid,bAxis_at,Pi.single_apply,mid_idx,last_idx,none_idx,inl_idx,inr_idx,
      show (3:Fin 5)≠1 by decide,show (3:Fin 5)≠2 by decide,
      show (4:Fin 5)≠1 by decide,show (4:Fin 5)≠2 by decide] <;>
      (try split_ifs) <;>
      (try simp_all [Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,Pi.single_apply,Fin.ext_iff,Fin.coe_castLE]) <;>
      (first | rfl | omega | ring)

  · fin_cases a <;> fin_cases r <;> fin_cases j <;>
      simp [cdm0,cdm1,cdm2,cdm3,cdm4,cdExtraT,cd0,cd1,cd2,cdSat,col0Start,col0Mid,col2Start,
      col2Mid,axis,sRow,tRow,literalTailStart,literalTailMid,bAxis_at,Pi.single_apply,mid_idx,last_idx,none_idx,inl_idx,inr_idx,
      show (3:Fin 5)≠1 by decide,show (3:Fin 5)≠2 by decide,
      show (4:Fin 5)≠1 by decide,show (4:Fin 5)≠2 by decide] <;>
      (try split_ifs) <;>
      (try simp_all [Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,Pi.single_apply,Fin.ext_iff,Fin.coe_castLE]) <;>
      (first | rfl | omega | ring)


theorem literal_cd_columns_real {N : ℕ} (a : Fin 5) (b : Second N) (r : R N) :
    star (cdm N a b r)=cdm N a b r := by
  fin_cases a <;> rcases b with _|(j|j) <;> rcases r with r|(r|r) <;>
    simp [cdm0,cdm1,cdm2,cdm3,cdm4,cd0,cd1,cd2,cdSat,col0Start,col0Mid,col2Start,
      col2Mid,axis,sRow,tRow,literalTailStart,literalTailMid,e,path,Pi.single_apply] <;>
    (try split_ifs) <;> (try simp_all [Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,Pi.single_apply,map_ofNat])

end PPTRank.CDChain

#print axioms PPTRank.CDChain.cd_literal_top_mid
#print axioms PPTRank.CDChain.cd_literal_top_start
#print axioms PPTRank.CDChain.cd_literal_satellite_rows
#print axioms PPTRank.CDChain.cd_literal_tail_rows
#print axioms PPTRank.CDChain.literal_cd_columns_real
