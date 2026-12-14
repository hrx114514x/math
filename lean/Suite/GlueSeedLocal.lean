import Suite.GlueSeedRange

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

variable {I : Type*} [Fintype I]
def label (a : Fin 2) (i : I) : I ⊕ I := if a=0 then Sum.inl i else Sum.inr i

noncomputable def reducedFirst (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ∑ i, X (label a i) (label b i)

noncomputable def reducedSecond (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) : Matrix I I ℂ :=
  fun i j => X (.inl i) (.inl j) + X (.inr i) (.inr j)

noncomputable def seedBody (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (shift n)ᴴ * shift n + uCol n * (uCol n)ᴴ

theorem seed_body_psd (n : ℕ) : (seedBody n).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.posSemidef_self_mul_conjTranspose _)

theorem seed_body_trace (n : ℕ) (hn : 0<n) :
    ∑ i, seedBody n i i = (n : ℂ) + 17/8 := by
  have h0 : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro h; have hh := congrArg Fin.val h; change 0=n at hh; omega
  have hd : ∀ i : Fin (n+1), seedBody n i i =
      (if i ≠ Fin.last n then 1 else 0) +
      (if i=0 then 9/16 else 0) + (if i=Fin.last n then 25/16 else 0) := by
    intro i
    change ((shift n)ᴴ * shift n) i i + (uCol n * (uCol n)ᴴ) i i = _
    rw [shift_right_gram]
    by_cases hi : i=0
    · subst i; norm_num [Matrix.mul_apply,uCol,h0,map_div₀]
    · by_cases hj : i=Fin.last n
      · subst i; norm_num [Matrix.mul_apply,uCol,h0.symm,map_div₀]
      · simp [Matrix.mul_apply,uCol,hi,hj]
  simp_rw [hd, Finset.sum_add_distrib]
  have es : ∑ i : Fin (n+1), (if i ≠ Fin.last n then (1:ℂ) else 0) = n := by
    have hh : ∀ i : Fin (n+1), (if i ≠ Fin.last n then (1:ℂ) else 0) =
          1-(if i=Fin.last n then 1 else 0) := by
      intro i; by_cases hi : i=Fin.last n <;> simp [hi]
    simp_rw [hh,Finset.sum_sub_distrib]
    simp [Nat.cast_add]
  rw [es]
  simp
  ring

/-- The two local density matrices of each original shift seed have ranks 2 and
N, respectively; the first is diagonal with the exact positive traces. -/
theorem shift_seed_full_local_rank (n : ℕ) (hn : 3≤n) :
    (reducedFirst (seed (shift n) (uCol n))).rank = 2 ∧
    (reducedSecond (seed (shift n) (uCol n))).rank = n+1 := by
  have red2 : reducedSecond (seed (shift n) (uCol n)) = 1 + seedBody n := by
    ext i j; rfl
  have pos2 : (1+seedBody n).PosDef := Matrix.PosDef.one.add_posSemidef (seed_body_psd n)
  have red1 : reducedFirst (seed (shift n) (uCol n)) =
      Matrix.diagonal (fun a : Fin 2 => if a=0 then (↑(n+1):ℂ) else n+17/8) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [reducedFirst,label,seed,Matrix.one_apply]
    · simp [reducedFirst,label,seed,shift_apply]
    · simp [reducedFirst,label,seed,Matrix.conjTranspose_apply,shift_apply]
    · simpa [reducedFirst,label,seed,seedBody] using seed_body_trace n (by omega)
  have pos1 : (reducedFirst (seed (shift n) (uCol n))).PosDef := by
    rw [red1, Matrix.posDef_diagonal_iff]
    intro i
    split_ifs
    · exact_mod_cast Nat.succ_pos n
    · have hn0 : (0 : ℂ) ≤ n := by exact_mod_cast Nat.zero_le n
      exact add_pos_of_nonneg_of_pos hn0 (by norm_num [Complex.lt_def])
  refine ⟨by simpa using Matrix.rank_of_isUnit _ pos1.isUnit,?_⟩
  rw [red2]
  simpa using Matrix.rank_of_isUnit _ pos2.isUnit

#print axioms shift_seed_full_local_rank
end LeanSuite.GlueSeed
