import Suite.RankV10CDPathCyclic

namespace PPTRank.CDChain
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

abbrev R (N : ℕ) := Fin N ⊕ (Fin 3 ⊕ Fin 3)
abbrev Mid (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Full (N : ℕ) := Matrix (R N) (R N) ℂ

def mid {N : ℕ} (H : Full N) : Mid N := H.submatrix Sum.inl Sum.inl

/-- The edges needed in the supported perturbation argument. Left is
the middle CD block J₂, right-left is J₁, right-right is J₃. -/
def Separated {N : ℕ} (H : Full N) : Prop :=
  (∀ i s,H (.inl i) (.inr s)=0) ∧
  (∀ s i,H (.inr s) (.inl i)=0) ∧
  (∀ t s,H (.inr (.inr t)) (.inr (.inl s))=0)

def col0Mid {N : ℕ} (i : Fin N) : R N→ℂ := Pi.single (.inl i) 1

def col0Start (N : ℕ) : R N→ℂ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

def col2Mid {N : ℕ} (tail : Fin 3→Fin N→ℂ) (i : Fin N) : R N→ℂ
  | .inl j => path N j i
  | .inr (.inl s) => if s=0 ∧ i.val=0 then 1 else 0
  | .inr (.inr t) => tail t i

def col2Start (N : ℕ) (tail : Fin 3→ℂ) : R N→ℂ
  | .inl i => e N 0 i
  | .inr (.inl _) => 0
  | .inr (.inr t) => tail t

noncomputable def form {N : ℕ} (H : Full N) (x y : R N→ℂ) : ℂ :=
  ∑ r,star (x r)*(H*ᵥy) r

theorem form_single_right {N : ℕ} (H : Full N) (x : R N→ℂ) (i : R N) :
    form H x (Pi.single i 1)=∑ r,star (x r)*H r i := by
  simp only [form,Matrix.mulVec_single_one,Matrix.transpose_apply]

theorem form_single_left {N : ℕ} (H : Full N) (i : R N) (y : R N→ℂ) :
    form H (Pi.single i 1) y=(H*ᵥy) i := by
  unfold form
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply,hj]
  · simp

theorem star_path {N : ℕ} (i j : Fin N) :
    star (path N j i)=path N i j := by
  unfold path
  by_cases h : j.val+1=i.val ∨ i.val+1=j.val
  · rw [if_pos h,if_pos (h.elim Or.inr Or.inl)]
    simp
  · rw [if_neg h,if_neg (fun h'=>h (h'.elim Or.inr Or.inl))]
    simp

theorem form_two_zero_middle {N : ℕ} (H : Full N) (sep : Separated H)
    (t : Fin 3→Fin N→ℂ) (i j : Fin N) :
    form H (col2Mid t i) (col0Mid j) = (path N * mid H) i j := by
  rw [col0Mid,form_single_right,Fintype.sum_sum_type,Matrix.mul_apply]
  simp only [col2Mid,sep.2.1,mul_zero,Finset.sum_const_zero,add_zero,star_path,mid,
    Matrix.submatrix_apply]

theorem form_zero_two_middle {N : ℕ} (G : Full N) (sep : Separated G)
    (t : Fin 3→Fin N→ℂ) (i j : Fin N) :
    form G (col0Mid i) (col2Mid t j) = (mid G * path N) i j := by
  rw [col0Mid,form_single_left,Matrix.mul_apply]
  change (∑ r : R N,G (.inl i) r*col2Mid t j r) = _
  rw [Fintype.sum_sum_type]
  simp only [col2Mid,sep.1,zero_mul,Finset.sum_const_zero,add_zero,mid,
    Matrix.submatrix_apply]

theorem form_zero_zero_middle {N : ℕ} (H : Full N) (i j : Fin N) :
    form H (col0Mid i) (col0Mid j) = mid H i j := by
  simp only [col0Mid,form_single_left,Matrix.mulVec_single_one,Matrix.transpose_apply,
    mid,Matrix.submatrix_apply]

theorem form_zero_two_start {N : ℕ} (G : Full N) (sep : Separated G)
    (t : Fin 3→ℂ) (i : Fin N) :
    form G (col0Mid i) (col2Start N t) = (mid G *ᵥ e N 0) i := by
  rw [col0Mid,form_single_left]
  change (∑ r : R N,G (.inl i) r*col2Start N t r) = _
  rw [Fintype.sum_sum_type]
  simp only [col2Start,sep.1,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem mul_start_left_zero {N : ℕ} (H : Full N) (sep : Separated H) (i : Fin N) :
    (H *ᵥ col0Start N) (.inl i)=0 := by
  change (∑ r : R N, H (.inl i) r*col0Start N r)=0
  rw [Fintype.sum_sum_type]
  simp only [col0Start,mul_zero,sep.1,zero_mul,Finset.sum_const_zero,zero_add]

theorem mul_start_tail_zero {N : ℕ} (H : Full N) (sep : Separated H) (i : Fin 3) :
    (H *ᵥ col0Start N) (.inr (.inr i))=0 := by
  change (∑ r : R N, H (.inr (.inr i)) r*col0Start N r)=0
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [col0Start,mul_zero,sep.2.2,zero_mul,Finset.sum_const_zero,zero_add]

theorem form_two_zero_start {N : ℕ} (H : Full N) (sep : Separated H)
    (t : Fin 3→Fin N→ℂ) (i : Fin N) :
    form H (col2Mid t i) (col0Start N) =
      (H *ᵥ col0Start N) (.inr (.inl 0))*e N 0 i := by
  unfold form
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [mul_start_left_zero H sep,mul_start_tail_zero H sep,mul_zero,
    Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_eq_single (0:Fin 3)]
  · by_cases h : i.val=0 <;> simp [col2Mid,e,h]
  · intro j _ hj
    simp [col2Mid,hj]
  · simp

/-- Symbolic CD middle-block elimination from the three actual source
crossed-block identities. Arbitrary tail data survive the computation:
only the stipulated off-block zeros are needed. No finite numerical
rank or inductive hypothesis on a smaller CD matrix is used. -/
theorem cd_middle_from_supported_perturbation {N : ℕ}
    (H G : Full N) (sH : Separated H) (sG : Separated G)
    (t : Fin 3→Fin N→ℂ) (v : Fin 3→ℂ)
    (diag : ∀ i j, form H (col0Mid i) (col0Mid j)=form G (col0Mid i) (col0Mid j))
    (cross : ∀ i j, form H (col2Mid t i) (col0Mid j)=form G (col0Mid i) (col2Mid t j))
    (start : ∀ i, form H (col2Mid t i) (col0Start N)=form G (col0Mid i) (col2Start N v)) :
    let c := (H *ᵥ col0Start N) (.inr (.inl 0))
    mid H=c • (1:Mid N) ∧ mid G=c • (1:Mid N) := by
  dsimp only
  have eHG : mid H=mid G := by
    apply Matrix.ext
    intro i j
    simpa only [form_zero_zero_middle] using diag i j
  have hc : path N * mid G=mid G * path N := by
    apply Matrix.ext
    intro i j
    simpa only [form_two_zero_middle H sH,form_zero_two_middle G sG,eHG] using cross i j
  have e0 : mid G *ᵥ e N 0 = (H *ᵥ col0Start N) (.inr (.inl 0)) • e N 0 := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul]
    have h := start i
    rw [form_two_zero_start H sH,form_zero_two_start G sG] at h
    exact h.symm
  have eT := commutes_path_eq_scalar_of_first_column (mid G) _ hc e0
  exact ⟨eHG.trans eT,eT⟩

end PPTRank.CDChain

#print axioms PPTRank.CDChain.cd_middle_from_supported_perturbation

