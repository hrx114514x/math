import Suite.GlueSeedFactor

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def embMat (e : A ↪ B) : Matrix B A ℂ :=
  fun j i => if e i=j then 1 else 0

theorem emb_isometry (e : A ↪ B) : (embMat e)ᴴ*embMat e=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.mul_apply, Matrix.one_apply, embMat, ite_mul, mul_ite, apply_ite]
  · rw [Matrix.one_apply_ne h, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : e i=k
    · have hj : e j ≠ k := fun hj => h (e.injective (hi.trans hj.symm))
      simp [embMat, hi, hj]
    · simp [embMat,hi]

theorem emb_projection (e : A ↪ B) (i j : B) :
    (embMat e*(embMat e)ᴴ) i j = if i=j ∧ i ∈ Set.range e then 1 else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    by_cases h : i ∈ Set.range e
    · rcases h with ⟨a,rfl⟩
      simp [Matrix.mul_apply, embMat, e.injective.eq_iff, ite_mul, mul_ite, apply_ite]
    · rw [if_neg (by simp [h]), Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by
        have hn : e k ≠ i := fun hk => h ⟨k,hk⟩
        simp [embMat,hn]
  · rw [if_neg (by simp [hij]), Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : e k=i
    · have hj : e k ≠ j := fun hj => hij (hi.symm.trans hj)
      simp [embMat,hi,hj,hij]
    · simp [embMat,hi]

noncomputable def shift (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  embMat (Fin.succEmb n) * (embMat (Fin.castSuccEmb (n:=n)))ᴴ

theorem up_range (n : ℕ) (i : Fin (n+1)) :
    i ∈ Set.range (Fin.succEmb n) ↔ i ≠ 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    intro h
    have hh := congrArg Fin.val h
    change a.val + 1 = 0 at hh
    omega
  · intro h
    have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
    refine ⟨⟨i.val-1, by omega⟩, ?_⟩
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    omega

theorem down_range (n : ℕ) (i : Fin (n+1)) :
    i ∈ Set.range (Fin.castSuccEmb (n:=n)) ↔ i ≠ Fin.last n := by
  constructor
  · rintro ⟨a, rfl⟩
    intro h
    have hh := congrArg Fin.val h
    change a.val = n at hh
    omega
  · intro h
    have hv : i.val ≠ n := fun hv => h (Fin.ext hv)
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    apply Fin.ext
    rfl

theorem shift_apply (n : ℕ) (i j : Fin (n+1)) :
    shift n i j = if i.val=j.val+1 then 1 else 0 := by
  classical
  by_cases hj : j = Fin.last n
  · subst j
    rw [if_neg (by have := i.isLt; change ¬ i.val=n+1; omega), shift, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hk : Fin.castSuccEmb (n:=n) k ≠ Fin.last n := (down_range n _).mp ⟨k,rfl⟩
    simp [embMat,hk]
  · obtain ⟨a,ha⟩ := (down_range n j).mpr hj
    subst j
    rw [shift, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp [embMat, Fin.ext_iff, eq_comm]
    · intro b _ hb
      have hba : Fin.castSuccEmb (n:=n) b ≠ Fin.castSuccEmb (n:=n) a :=
        fun h => hb (Fin.castSuccEmb.injective h)
      simp [embMat,hba,hb]
    · simp

theorem shift_right_gram (n : ℕ) (i j : Fin (n+1)) :
    ((shift n)ᴴ*shift n) i j = if i=j ∧ i ≠ Fin.last n then 1 else 0 := by
  have he : (shift n)ᴴ*shift n =
      embMat (Fin.castSuccEmb (n:=n))*(embMat (Fin.castSuccEmb (n:=n)))ᴴ := by
    simp only [shift, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (embMat (Fin.succEmb n))ᴴ, emb_isometry,
      Matrix.one_mul]
  rw [he, emb_projection]
  simp only [down_range]

theorem shift_left_gram (n : ℕ) (i j : Fin (n+1)) :
    (shift n*(shift n)ᴴ) i j = if i=j ∧ i ≠ 0 then 1 else 0 := by
  have he : shift n*(shift n)ᴴ =
      embMat (Fin.succEmb n)*(embMat (Fin.succEmb n))ᴴ := by
    simp only [shift, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (embMat (Fin.castSuccEmb (n:=n)))ᴴ,
      emb_isometry, Matrix.one_mul]
  rw [he, emb_projection]
  simp only [up_range]

noncomputable def uCol (n : ℕ) : Matrix (Fin (n+1)) Unit ℂ :=
  fun i _ => if i=0 then 3/4 else if i=Fin.last n then 5/4 else 0
noncomputable def vCol (n : ℕ) : Matrix (Fin (n+1)) Unit ℂ :=
  fun i _ => if i=0 then 5/4 else if i=Fin.last n then 3/4 else 0
noncomputable def pick (n : ℕ) (c : ℂ) : Matrix Unit (Fin (n+1)) ℂ :=
  fun _ i => if i=0 then c else 0

theorem u_leftInv (n : ℕ) : pick n (4/3)*uCol n=1 := by
  ext i j
  cases i; cases j
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n+1))]
  · norm_num [Matrix.one_apply,pick,uCol]
  · intro k _ hk
    simp [pick,hk]
  · simp
theorem v_leftInv (n : ℕ) : pick n (4/5)*vCol n=1 := by
  ext i j
  cases i; cases j
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n+1))]
  · norm_num [Matrix.one_apply,pick,vCol]
  · intro k _ hk
    simp [pick,hk]
  · simp

theorem shift_balance (n : ℕ) (hn : 0<n) :
    (shift n)ᴴ*shift n+uCol n*(uCol n)ᴴ =
      shift n*(shift n)ᴴ+vCol n*(vCol n)ᴴ := by
  have h0 : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro hc
    have hh := congrArg Fin.val hc
    change 0=n at hh
    omega
  have h1 : Fin.last n ≠ (0 : Fin (n+1)) := h0.symm
  ext i j
  change ((shift n)ᴴ*shift n) i j + (uCol n*(uCol n)ᴴ) i j =
    (shift n*(shift n)ᴴ) i j + (vCol n*(vCol n)ᴴ) i j
  rw [shift_right_gram, shift_left_gram]
  by_cases hij : i=j
  · subst j
    by_cases hi0 : i=0
    · subst i
      norm_num [Matrix.mul_apply,uCol,vCol,h0, map_div₀]
    · by_cases hi1 : i=Fin.last n
      · subst i
        norm_num [Matrix.mul_apply,uCol,vCol,h1, map_div₀]
      · simp [Matrix.mul_apply,uCol,vCol,hi0,hi1]
  · simp only [hij, false_and, if_false, zero_add]
    by_cases hi0 : i=0 <;> by_cases hi1 : i=Fin.last n <;>
      by_cases hj0 : j=0 <;> by_cases hj1 : j=Fin.last n
    all_goals try (exfalso; exact hij (hi0.trans hj0.symm))
    all_goals try (exfalso; exact hij (hi1.trans hj1.symm))
    all_goals norm_num [Matrix.mul_apply,uCol,vCol,hi0,hi1,hj0,hj1,h0,h1,
      Nat.ne_of_gt hn,map_div₀]

/-- The manuscript's explicit shift seeds are PPT with exact birank
(n+2,n+2) for a second factor of dimension n+1 (at least 4). -/
theorem shift_seed_ppt_birank (n : ℕ) (hn : 3≤n) :
    (seed (shift n) (uCol n)).PosSemidef ∧
    (seed (shift n) (uCol n)).rank=n+2 ∧
    (ptFirst (seed (shift n) (uCol n))).PosSemidef ∧
    (ptFirst (seed (shift n) (uCol n))).rank=n+2 := by
  simpa [Nat.add_assoc] using seed_PPT_birank (shift n) (uCol n) (vCol n)
    (pick n (4/3)) (pick n (4/5)) (u_leftInv n) (v_leftInv n)
    (shift_balance n (by omega))

#print axioms shift_seed_ppt_birank
end LeanSuite.GlueSeed
