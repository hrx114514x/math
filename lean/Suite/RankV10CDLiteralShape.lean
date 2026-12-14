import Suite.RankV10CDLiteralMiddle

namespace PPTRank.CDChain
open scoped Matrix BigOperators
set_option maxHeartbeats 1750000
set_option maxRecDepth 4500

def secLast {N : ℕ} (j : Fin 2) : Second N := some (.inr j)
def sRow {N : ℕ} (j : Fin 3) : R N := .inr (.inl j)
def tRow {N : ℕ} (j : Fin 3) : R N := .inr (.inr j)
def axis {N : ℕ} (r : R N) : R N→ℂ := Pi.single r 1

/-- Source CD first-leg slice 1, from Eq. (76), with N=n−3. -/
def cd1 (N : ℕ) : Second N→R N→ℂ
  | none => fun r=>match r with
    | .inl j => if j.val=0 ∧ 1<N then 1 else 0
    | .inr _ => 0
  | some (.inl i) => fun r=>match r with
    | .inl j => if i.val+1=N then (if j=i then -1 else 0)
        else if j.val+1<N then path N j i else 0
    | .inr (.inl s) => if s=0 ∧ i.val=0 ∧ 1<N then 1 else 0
    | .inr (.inr t) => if t=2 ∧ i.val+1=N then 1 else 0
  | some (.inr j) => axis (tRow (Fin.castLE (by decide) j))

/-- Source Cd first-leg satellite slices 3 and 4 with c₃=1,c₄=2.
The only nonzero columns are the initial prefix of length two. -/
def cdSat (N : ℕ) (s : Fin 3) (c : ℂ) : Second N→R N→ℂ
  | none => c • axis (sRow s)
  | some (.inl i) => if i.val=0 then axis (sRow 0)-axis (sRow s) else 0
  | some (.inr _) => 0

def cdm (N : ℕ) (a : Fin 5) : Second N→R N→ℂ :=
  if a=0 then cd0 N else if a=1 then cd1 N else if a=2 then cd2 N
  else if a=3 then cdSat N 1 1 else cdSat N 2 2

def CD (N : ℕ) : Matrix (R N) (In N) ℂ := fun r p=>cdm N p.1 p.2 r

theorem CD_as_literal02 (N : ℕ) : CD N=literal02 (cdm N) := by
  apply Matrix.ext
  intro r p
  by_cases h0 : p.1=0
  · simp [CD,literal02,cdm,h0]
  · by_cases h2 : p.1=2
    · subst_vars
      simp [CD,literal02,cdm,h0,h2]
    · simp [CD,literal02,h0,h2]

theorem tail_first (N : ℕ) : cdm N 1 (secLast 0)=axis (tRow 0) := by
  simp only [cdm,show (1:Fin 5)≠0 by decide,if_false,if_pos rfl]
  rfl

theorem tail_second (N : ℕ) : cdm N 1 (secLast 1)=axis (tRow 1) := by
  simp only [cdm,show (1:Fin 5)≠0 by decide,if_false,if_pos rfl]
  rfl

theorem tail_third (N : ℕ) : cdm N 2 (secLast 0)=axis (tRow 2) := by
  funext r
  rcases r with l|s
  · simp [cdm,cd2,secLast,axis,tRow,Pi.single_apply]
  · rcases s with s|t
    · simp [cdm,cd2,secLast,axis,tRow,Pi.single_apply]
    · by_cases z : t=2 <;> simp [cdm,cd2,secLast,axis,tRow,Pi.single_apply,z]

theorem sat_one (N : ℕ) : cdm N 3 none=axis (sRow 1) := by
  simp [cdm,cdSat]

theorem sat_two (N : ℕ) : cdm N 4 none=(2:ℂ) • axis (sRow 2) := by rfl

theorem sat_zero_add {N : ℕ} (i : Fin N) (hi : i.val=0) :
    cdm N 3 (secMid i)+cdm N 3 none=axis (sRow 0) := by
  simp [cdm,cdSat,secMid,hi]

theorem cd0_middle_basis {N : ℕ} (i : Fin N) : cdm N 0 (secMid i)=axis (.inl i) := by rfl

theorem cd0_tail_zero {N : ℕ} (j : Fin 2) : cdm N 0 (secLast j)=0 := by rfl

theorem sat_same_nonprefix_zero {N : ℕ} (b : Second N)
    (h : b ≠ none) (h' : ∀ i : Fin N,i.val=0→b≠secMid i) :
    cdm N 3 b=0 ∧ cdm N 4 b=0 := by
  cases b with
  | none => contradiction
  | some b =>
    cases b with
    | inr j => exact ⟨rfl,rfl⟩
    | inl i =>
      have e : i.val≠0 := fun hi=>h' i hi rfl
      simp [cdm,cdSat,e]

end PPTRank.CDChain

#print axioms PPTRank.CDChain.CD_as_literal02
#print axioms PPTRank.CDChain.tail_third
#print axioms PPTRank.CDChain.sat_zero_add

