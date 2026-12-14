import Suite.GlueSeedShift

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem seed_range_iff (S : Matrix I I ℂ) (u : Matrix I Unit ℂ)
    (w : Matrix Unit I ℂ) (hu : w*u=1) (v : I ⊕ I → ℂ) :
    v ∈ LinearMap.range (seed S u).mulVecLin ↔
      ∃ t : ℂ, ∀ i, v (.inr i) = (Sᴴ *ᵥ (v ∘ Sum.inl)) i + u i () * t := by
  let L : Matrix (I ⊕ I) (I ⊕ Unit) ℂ := Matrix.fromBlocks 1 0 Sᴴ u
  let W : Matrix (I ⊕ Unit) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 (-(w*Sᴴ)) w
  have hW : W*L=1 := by
    simp [W,L,hu, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hf : seed S u = L * Lᴴ := by
    simp [L, seed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
  have hWt : Lᴴ*Wᴴ=1 := by
    rw [← Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_one]
  have hr : v ∈ LinearMap.range (seed S u).mulVecLin ↔ ∃ y, L *ᵥ y = v := by
    rw [LinearMap.mem_range]
    simp only [Matrix.mulVecLin_apply, hf, ← Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨x,hx⟩; exact ⟨Lᴴ *ᵥ x,hx⟩
    · rintro ⟨y,hy⟩
      refine ⟨Wᴴ *ᵥ y, ?_⟩
      calc
        L *ᵥ (Lᴴ *ᵥ (Wᴴ *ᵥ y)) = L *ᵥ ((Lᴴ * Wᴴ) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec y Lᴴ Wᴴ]
        _ = v := by rw [hWt, Matrix.one_mulVec, hy]
  have left (y : I ⊕ Unit → ℂ) (i : I) : (L *ᵥ y) (.inl i) = y (.inl i) := by
    simp [L, Matrix.fromBlocks_mulVec, Function.comp_def]
  have right (y : I ⊕ Unit → ℂ) (i : I) :
      (L *ᵥ y) (.inr i) = (Sᴴ *ᵥ (y ∘ Sum.inl)) i + u i () * y (.inr ()) := by
    simp [L, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
  rw [hr]
  constructor
  · rintro ⟨y,hy⟩
    have hl : y ∘ Sum.inl = v ∘ Sum.inl := by
      funext i
      exact (left y i).symm.trans (congrFun hy (.inl i))
    exact ⟨y (.inr ()), fun i => by
      simpa only [hl] using (congrFun hy (.inr i)).symm.trans (right y i)⟩
  · rintro ⟨t,ht⟩
    let y : I ⊕ Unit → ℂ := Sum.elim (v ∘ Sum.inl) (fun _ => t)
    refine ⟨y, ?_⟩
    funext i
    cases i with
    | inl i => rw [left]; rfl
    | inr i => rw [right, ht]; rfl

theorem shift_range_first (n : ℕ) (x : Fin (n+1) ⊕ Fin (n+1) → ℂ) :
    x ∈ LinearMap.range (seed (shift n) (uCol n)).mulVecLin ↔
      ∃ t : ℂ, ∀ i, x (.inr i) = ((shift n)ᴴ *ᵥ (x ∘ Sum.inl)) i + uCol n i () * t :=
  seed_range_iff _ _ _ (u_leftInv n) _

theorem shift_range_transposed (n : ℕ) (hn : 0<n) (x : Fin (n+1) ⊕ Fin (n+1) → ℂ) :
    x ∈ LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin ↔
      ∃ t : ℂ, ∀ i, x (.inr i) = (shift n *ᵥ (x ∘ Sum.inl)) i + vCol n i () * t := by
  rw [seed_pt_formula _ _ _ (shift_balance n hn)]
  simpa using seed_range_iff (shift n)ᴴ _ _ (v_leftInv n) x

theorem shift_mulVec_succ (n : ℕ) (z : Fin (n+1) → ℂ) (i : Fin n) :
    (shift n *ᵥ z) i.succ = z i.castSucc := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.castSucc]
  · simp [shift_apply]
  · intro j _ hj
    have hh : i.val ≠ j.val := by
      intro e; apply hj; apply Fin.ext
      exact e.symm
    simp [shift_apply,hh]
  · simp

theorem adj_shift_mulVec_prev (n : ℕ) (z : Fin (n+1) → ℂ) (i : Fin n) :
    ((shift n)ᴴ *ᵥ z) i.castSucc = z i.succ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.succ]
  · simp [Matrix.conjTranspose_apply,shift_apply]
  · intro j _ hj
    have hh : ¬ j.val = i.val+1 := by
      intro e; apply hj; apply Fin.ext; exact e
    simp [Matrix.conjTranspose_apply,shift_apply,hh]
  · simp

theorem adj_shift_mulVec_last (n : ℕ) (z : Fin (n+1) → ℂ) :
    ((shift n)ᴴ *ᵥ z) (Fin.last n) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  have hh : ¬ j.val = n+1 := by
    have := j.isLt; simp; omega
  simp [Matrix.conjTranspose_apply,shift_apply,hh]

#print axioms shift_range_first
#print axioms shift_range_transposed
end LeanSuite.GlueSeed
