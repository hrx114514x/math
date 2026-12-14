import Suite.RankV10CDLiteralShape

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

abbrev BMat (N : ℕ) := Matrix (Second N) (Second N) ℂ

def cdIndex {N : ℕ} : Second N→ℕ
  | none => 0
  | some (.inl i) => i.val+1
  | some (.inr j) => N+1+j.val

theorem cdIndex_injective (N : ℕ) : Function.Injective (@cdIndex N) := by
  rintro (_|(i|i)) (_|(j|j)) h
  all_goals simp only [cdIndex] at h
  all_goals try rfl
  all_goals try omega
  · exact congrArg (fun x=>some (Sum.inl x)) (Fin.ext (by omega))
  · exact congrArg (fun x=>some (Sum.inr x)) (Fin.ext (by omega))

def corePoint {N : ℕ} (k : ℕ) (hk : k≤N) : Second N :=
  if h : k=0 then none else secMid (⟨k-1,by omega⟩ : Fin N)

theorem corePoint_index {N k : ℕ} (h : k≤N) : cdIndex (corePoint k h)=k := by
  unfold corePoint
  split
  · rename_i h0
    exact h0.symm
  · change (k-1)+1=k
    omega

def bAxis {N : ℕ} (b : Second N) : Second N→ℂ := Pi.single b 1

theorem bAxis_at {N : ℕ} (b q : Second N) :
    bAxis b q = if cdIndex q=cdIndex b then 1 else 0 := by
  simp only [(cdIndex_injective N).eq_iff,bAxis,Pi.single_apply]

def cdPath (N : ℕ) : BMat N :=
  fun i j=>if cdIndex i≤N ∧ cdIndex j≤N ∧
    (cdIndex i+1=cdIndex j ∨ cdIndex j+1=cdIndex i) then 1 else 0

def coreProj (N : ℕ) : BMat N :=
  Matrix.diagonal (fun b=>if cdIndex b≤N then 1 else 0)

def out {B : Type} (v w : B→ℂ) : Matrix B B ℂ := fun i j=>v i*w j

theorem out_mul {B : Type} [Fintype B] (v w : B→ℂ) (A : Matrix B B ℂ) :
    out v w * A=out v (Aᵀ*ᵥw) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,out,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>by ring)

theorem mul_out {B : Type} [Fintype B] (A : Matrix B B ℂ) (v w : B→ℂ) :
    A*out v w=out (A*ᵥv) w := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,out,Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _=>by ring)

theorem out_transpose {B : Type} (v w : B→ℂ) : (out v w)ᵀ=out w v := by
  apply Matrix.ext
  intro i j
  exact mul_comm _ _

theorem out_add_left {B : Type} (u v w : B→ℂ) : out (u+v) w=out u w+out v w := by
  ext i j
  exact add_mul _ _ _
theorem out_add_right {B : Type} (u v w : B→ℂ) : out u (v+w)=out u v+out u w := by
  ext i j
  exact mul_add _ _ _
theorem out_sub_right {B : Type} (u v w : B→ℂ) : out u (v-w)=out u v-out u w := by
  ext i j
  exact mul_sub _ _ _
theorem out_smul_right {B : Type} (c : ℂ) (u v : B→ℂ) :
    out u (c • v)=c • out u v := by
  apply Matrix.ext
  intro i j
  change u i*(c*v j)=c*(u i*v j)
  ring

theorem cdPath_transpose (N : ℕ) : (cdPath N)ᵀ=cdPath N := by
  apply Matrix.ext
  intro i j
  change (if cdIndex j≤N ∧ cdIndex i≤N ∧
      (cdIndex j+1=cdIndex i ∨ cdIndex i+1=cdIndex j) then (1:ℂ) else 0)=_
  unfold cdPath
  split_ifs <;> simp_all [and_comm,or_comm,and_assoc,and_left_comm]

theorem cdPath_column {N : ℕ} (b : Second N) :
    cdPath N *ᵥ bAxis b = (cdPath N)ᵀ b := by
  simp only [bAxis,Matrix.mulVec_single_one]

def zP (N : ℕ) : Second N := none
def fP (N : ℕ) (hN : 2≤N) : Second N := corePoint 1 (by omega)
def eP (N : ℕ) : Second N := corePoint N le_rfl
def pP (N : ℕ) : Second N := corePoint (N-1) (by omega)
def sP (N : ℕ) : Second N := corePoint (N-2) (by omega)
def t0 (N : ℕ) : Second N := secLast 0
def t1 (N : ℕ) : Second N := secLast 1

@[simp] theorem zP_idx (N : ℕ) : cdIndex (zP N)=0 := rfl
@[simp] theorem fP_idx (N : ℕ) (hN : 2≤N) : cdIndex (fP N hN)=1 := corePoint_index _
@[simp] theorem eP_idx (N : ℕ) : cdIndex (eP N)=N := corePoint_index _
@[simp] theorem pP_idx (N : ℕ) : cdIndex (pP N)=N-1 := corePoint_index _
@[simp] theorem sP_idx (N : ℕ) : cdIndex (sP N)=N-2 := corePoint_index _
@[simp] theorem t0_idx (N : ℕ) : cdIndex (t0 N)=N+1 := by rfl
@[simp] theorem t1_idx (N : ℕ) : cdIndex (t1 N)=N+2 := by rfl

theorem cdPath_mul_z {N : ℕ} (hN : 2≤N) :
    cdPath N *ᵥ bAxis (zP N)=bAxis (fP N hN) := by
  rw [cdPath_column]
  funext b
  have E : (cdIndex b≤N ∧ 0≤N ∧ (cdIndex b+1=0 ∨ 0+1=cdIndex b)) ↔ cdIndex b=1 := by omega
  simp only [Matrix.transpose_apply,cdPath,bAxis_at,zP_idx,fP_idx,E]

theorem cdPath_mul_e {N : ℕ} (hN : 2≤N) :
    cdPath N *ᵥ bAxis (eP N)=bAxis (pP N) := by
  rw [cdPath_column]
  funext b
  have E : (cdIndex b≤N ∧ N≤N ∧ (cdIndex b+1=N ∨ N+1=cdIndex b)) ↔ cdIndex b=N-1 := by omega
  simp only [Matrix.transpose_apply,cdPath,bAxis_at,eP_idx,pP_idx,E]

theorem cdPath_mul_p {N : ℕ} (hN : 2≤N) :
    cdPath N *ᵥ bAxis (pP N)=bAxis (sP N)+bAxis (eP N) := by
  rw [cdPath_column]
  funext b
  have E : (cdIndex b≤N ∧ N-1≤N ∧ (cdIndex b+1=N-1 ∨ N-1+1=cdIndex b)) ↔
      cdIndex b=N-2 ∨ cdIndex b=N := by omega
  simp only [Matrix.transpose_apply,cdPath,bAxis_at,pP_idx,sP_idx,eP_idx,Pi.add_apply,E]
  by_cases A : cdIndex b=N-2 <;> by_cases B : cdIndex b=N <;> simp [A,B] <;> omega

def cdModified (N : ℕ) : BMat N :=
  cdPath N - out (bAxis (eP N)) (bAxis (pP N)) -
    out (bAxis (pP N)) (bAxis (eP N)) -
    out (bAxis (eP N)) (bAxis (eP N))

theorem cdModified_transpose (N : ℕ) : (cdModified N)ᵀ=cdModified N := by
  simp only [cdModified,Matrix.transpose_sub,cdPath_transpose,out_transpose]
  abel

/-- The apparent nonsymmetry of the two padded path matrices is
exactly corrected by the actual last row of the tail. -/
theorem cd_hard_pair_padding {N : ℕ} (hN : 2≤N) :
    let e := bAxis (eP N)
    let p := bAxis (pP N)
    let s := bAxis (sP N)
    let u := bAxis (t0 N)
    let v := bAxis (t1 N)
    (cdModified N)ᵀ * cdPath N +
      (out u e+out v (e+v)+out e (s+p+u+v)) =
      cdPath N*cdPath N-out e e-out p p+
        (out u e+out e u+out v e+out e v+out v v) := by
  dsimp only
  rw [cdModified_transpose]
  simp only [cdModified,Matrix.sub_mul,out_mul,cdPath_transpose,
    cdPath_mul_e hN,cdPath_mul_p hN,out_add_right]
  abel

end PPTRank.CDChain

#print axioms PPTRank.CDChain.cd_hard_pair_padding
