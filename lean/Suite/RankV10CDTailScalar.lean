import Suite.RankV10CDEndForm

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

local notation "u[" i "]" => ((Pi.single (i : Fin 3) (1:ℂ)) : Fin 3→ℂ)

private theorem tailReadT14 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 1 (secMid p))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS15 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 1 (secMid l))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT15 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 1 (secMid l))=u[2] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL15 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 1 (secMid l))=-Pi.single l 1 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  by_cases e : i=l <;> simp [e,vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS16 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 1 (secLast 0))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT16 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 1 (secLast 0))=u[0] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL16 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 1 (secLast 0))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  simp [vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS17 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 1 (secLast 1))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT17 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 1 (secLast 1))=u[1] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL17 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 1 (secLast 1))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  simp [vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT24 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 2 (secMid p))=u[2] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS25 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 2 (secMid l))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT25 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 2 (secMid l))=u[0]+u[1] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL25 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 2 (secMid l))=Pi.single p 1 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  by_cases e : i=p
  · have e' : i.val+1=l.val := by rw [e,hp]
    simp [e,e',vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega
  · have e' : i.val+1≠l.val := fun h=>e (Fin.ext (by omega))
    have e'' : l.val+1≠i.val := by omega
    simp [e,e',e'',show N≠i.val by omega,vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS26 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 2 (secLast 0))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT26 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 2 (secLast 0))=u[2] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL26 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 2 (secLast 0))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  simp [vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadS27 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vS (cdm N 2 (secLast 1))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vS,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadT27 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vT (cdm N 2 (secLast 1))=u[1]+u[2] := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  fin_cases i <;> simp [vT,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadL27 {N : ℕ} (l p : Fin N) (hl : l.val+1=N) (hp : p.val+1=l.val) (hN : 2≤N) :
    vL (cdm N 2 (secLast 1))=0 := by
  have H1 : l.val≠0 := by omega
  have H2 : p.val+1≠N := by omega
  have H3 : p.val+1=N-1 := by omega
  have H4 : N≠N-1 := by omega
  have H5 : N≠N-2 := by omega
  have H6 : N-1≠N-2 := by omega
  have H7 : l.val≠N := Nat.ne_of_lt l.isLt
  have H8 : l.val=N-1 := by omega
  have H9 : l.val≠N-2 := by omega
  funext i
  simp [vL,cdm,cd1,cd2,col2Mid,literalTailMid,path,axis,sRow,tRow,secMid,secLast,Pi.single_apply,hl,hp,H1,H2,H3,H4,H5,H6,H7,H8,H9] <;> omega

private theorem tailReadOnePenultAtSelf {N : ℕ} (l p : Fin N)
    (hl : l.val+1=N) (hp : p.val+1=l.val) :
    vL (cdm N 1 (secMid p)) p=0 := by
  have A : p.val+1≠N := by omega
  have B : p.val+1<N := by omega
  have C : p.val+1≠p.val := by omega
  simp [vL,cdm,cd1,secMid,path,A,B,C]

private theorem tailReadTwoPenultAtLast {N : ℕ} (l p : Fin N)
    (hp : p.val+1=l.val) : vL (cdm N 2 (secMid p)) l=1 := by
  simp [vL,cdm,cd2,col2Mid,secMid,path,hp]

private theorem tail_overlap_rewrite {N : ℕ} (v w : R N→ℂ) :
    overlap v w=∑ i,star (vL v i)*vL w i := rfl

private theorem sum_right_single {N : ℕ} (p : Fin N) (v : Fin N→ℂ) :
    (∑ i,star (v i)*(Pi.single p 1 : Fin N→ℂ) i)=star (v p) := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ h; simp [Pi.single_apply,h]
  · simp

private theorem sum_left_single {N : ℕ} (p : Fin N) (v : Fin N→ℂ) :
    (∑ i,star ((Pi.single p 1 : Fin N→ℂ) i)*v i)=v p := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ h; simp [Pi.single_apply,h]
  · simp

private theorem sum_right_neg_single {N : ℕ} (p : Fin N) (v : Fin N→ℂ) :
    (∑ i,star (v i)*(-(Pi.single p 1 : Fin N→ℂ)) i)=-star (v p) := by
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,sum_right_single]

private theorem sum_left_neg_single {N : ℕ} (p : Fin N) (v : Fin N→ℂ) :
    (∑ i,star ((-(Pi.single p 1 : Fin N→ℂ)) i)*v i)=-v p := by
  simp only [Pi.neg_apply,star_neg,neg_mul,Finset.sum_neg_distrib,sum_left_single]

/-- The 3-dimensional CD tail is the same scalar as the whole
arbitrary-length middle, from actual crossed Gram equations. -/
theorem literal_CD_tail_scalar {N : ℕ} (hN : 2≤N) (H G : Full N)
    (hH : H.IsHermitian) (hG : G.IsHermitian) (sH : Separated H) (sG : Separated G)
    (c : ℂ) (mH : mid H=c • (1:Mid N)) (mG : mid G=c • (1:Mid N))
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N) :
    tailBlock H=c • (1:End) ∧ tailBlock G=c • (1:End) := by
  let l : Fin N := ⟨N-1,by omega⟩
  let p : Fin N := ⟨N-2,by omega⟩
  have hl : l.val+1=N := by dsimp [l]; omega
  have hp : p.val+1=l.val := by dsimp [l,p]; omega
  have hpl : p≠l := fun h=>by have H := congrArg Fin.val h; omega
  have hlp := Ne.symm hpl
  have Q (a s : Fin 5) (b w : Second N) := literal_CD_cross_form H G eq a s b w
  simp only [form_three_blocks H hH sH c mH,form_three_blocks G hG sG c mG] at Q
  have E0 := Q 1 2 (secMid l) (secLast 0)
  have E1 := Q 1 2 (secMid l) (secLast 1)
  have E2 := Q 1 2 (secMid l) (secMid l)
  have E3 := Q 1 1 (secLast 0) (secLast 0)
  have E4 := Q 1 1 (secLast 0) (secLast 1)
  have E5 := Q 1 1 (secLast 0) (secMid l)
  have E6 := Q 1 1 (secMid l) (secLast 0)
  have E7 := Q 1 1 (secMid l) (secLast 1)
  have E8 := Q 1 1 (secMid l) (secMid l)
  have E9 := Q 1 2 (secLast 0) (secMid l)
  have E10 := Q 1 2 (secLast 0) (secLast 1)
  have E11 := Q 1 2 (secLast 0) (secMid p)
  have E12 := Q 1 1 (secLast 1) (secLast 0)
  have E13 := Q 1 1 (secLast 1) (secLast 1)
  have E14 := Q 1 1 (secLast 1) (secMid l)
  have E15 := Q 1 2 (secMid p) (secLast 0)
  have E16 := Q 1 2 (secMid p) (secLast 1)
  have E17 := Q 1 2 (secMid p) (secMid l)
  simp only [tail_overlap_rewrite,tailReadT14 l p hl hp hN,
    tailReadS15 l p hl hp hN,
    tailReadT15 l p hl hp hN,
    tailReadL15 l p hl hp hN,
    tailReadS16 l p hl hp hN,
    tailReadT16 l p hl hp hN,
    tailReadL16 l p hl hp hN,
    tailReadS17 l p hl hp hN,
    tailReadT17 l p hl hp hN,
    tailReadL17 l p hl hp hN,
    tailReadT24 l p hl hp hN,
    tailReadS25 l p hl hp hN,
    tailReadT25 l p hl hp hN,
    tailReadL25 l p hl hp hN,
    tailReadS26 l p hl hp hN,
    tailReadT26 l p hl hp hN,
    tailReadL26 l p hl hp hN,
    tailReadS27 l p hl hp hN,
    tailReadT27 l p hl hp hN,
    tailReadL27 l p hl hp hN,
    Pi.zero_apply,star_zero,mul_zero,zero_mul,Finset.sum_const_zero,sum_right_single,
    sum_left_single,sum_right_neg_single,sum_left_neg_single,Pi.single_apply,hpl,hlp,
    if_true,if_false,tailReadOnePenultAtSelf l p hl hp,tailReadTwoPenultAtLast l p hp,
    star_one,neg_zero,mul_neg,mul_one,bil_zero_first,bil_zero_second,bil_add_first,bil_add_second,
    bil_single,add_zero,zero_add] at E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17

  have Z : (∑ i : Fin N,star (vL (cdm N 1 (secMid p)) i)*(if i=p then 1 else 0))=0 := by
    rw [Finset.sum_eq_single p]
    · simp [tailReadOnePenultAtSelf l p hl hp]
    · intro i _ hin; simp [hin]
    · simp
  rw [Z,mul_zero] at E17
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change tailBlock H 0 0 = c * 1
      linear_combination E3 - E9 + E10 - E11 - E16 + E17
    · change tailBlock H 0 1 = c * 0
      linear_combination E4 - E10 + E11 + E16
    · change tailBlock H 0 2 = c * 0
      linear_combination E5 - E11
    · change tailBlock H 1 0 = c * 0
      linear_combination E0 - E3 - E8 + E9 - E10 + E11 + E16
    · change tailBlock H 1 1 = c * 1
      linear_combination E1 - E4 - E7 - E8 + E10 - E11 + E17
    · change tailBlock H 1 2 = c * 0
      linear_combination E2 - E5 - E6 - E7 + E11 + E15 + E16
    · change tailBlock H 2 0 = c * 0
      linear_combination E15
    · change tailBlock H 2 1 = c * 0
      linear_combination E16
    · change tailBlock H 2 2 = c * 1
      linear_combination E17
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change tailBlock G 0 0 = c * 1
      linear_combination -E9 + E10 - E11 - E16 + E17
    · change tailBlock G 0 1 = c * 0
      linear_combination -E10 + E11 + E16
    · change tailBlock G 0 2 = c * 0
      linear_combination -E11
    · change tailBlock G 1 0 = c * 0
      linear_combination E0 - E3 - E8 + E9 - E10 + E11 - E12 + E16
    · change tailBlock G 1 1 = c * 1
      linear_combination E1 - E4 - E7 - E8 + E10 - E11 - E13 + E17
    · change tailBlock G 1 2 = c * 0
      linear_combination E2 - E5 - E6 - E7 + E11 - E14 + E15 + E16
    · change tailBlock G 2 0 = c * 0
      linear_combination -E6 + E15
    · change tailBlock G 2 1 = c * 0
      linear_combination -E7 + E16
    · change tailBlock G 2 2 = c * 1
      linear_combination -E8 + E17

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_tail_scalar

