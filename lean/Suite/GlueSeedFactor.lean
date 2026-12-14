import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem rank_gram_of_left_inverse (L : Matrix I J ℂ) (W : Matrix J I ℂ)
    (hi : W*L=1) : (L*Lᴴ).rank = Fintype.card J := by
  have ht : Lᴴ*Wᴴ=1 := by
    rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
  have hr : L.rank ≤ Fintype.card J := Matrix.rank_le_card_width L
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans hr) ?_
  have h : W*(L*Lᴴ)*Wᴴ=(1 : Matrix J J ℂ) := by
    calc
      _ = (W*L)*(Lᴴ*Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [hi,ht]
  calc
    Fintype.card J = (1 : Matrix J J ℂ).rank := Matrix.rank_one.symm
    _ = (W*(L*Lᴴ)*Wᴴ).rank := congrArg Matrix.rank h.symm
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

noncomputable def seed (S : Matrix I I ℂ) (u : Matrix I Unit ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 1 S Sᴴ (Sᴴ*S+u*uᴴ)

/-- Partial transpose on the two-dimensional block labels. The local
second-system row and column coordinates do not move. -/
def ptFirst (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ
  | .inl i, .inl j => X (.inl i) (.inl j)
  | .inl i, .inr j => X (.inr i) (.inl j)
  | .inr i, .inl j => X (.inl i) (.inr j)
  | .inr i, .inr j => X (.inr i) (.inr j)

private theorem seed_factor (S : Matrix I I ℂ) (u : Matrix I Unit ℂ) :
    seed S u =
      (Matrix.fromBlocks 1 0 Sᴴ u) * (Matrix.fromBlocks 1 0 Sᴴ u)ᴴ := by
  simp [seed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]

theorem seed_psd_rank (S : Matrix I I ℂ) (u : Matrix I Unit ℂ)
    (w : Matrix Unit I ℂ) (hu : w*u=1) :
    (seed S u).PosSemidef ∧ (seed S u).rank=Fintype.card I+1 := by
  let L : Matrix (I ⊕ I) (I ⊕ Unit) ℂ := Matrix.fromBlocks 1 0 Sᴴ u
  let W : Matrix (I ⊕ Unit) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 (-(w*Sᴴ)) w
  have hW : W*L=1 := by
    simp [W,L,hu, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  rw [seed_factor]
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose L,
    by simpa using rank_gram_of_left_inverse L W hW⟩

theorem seed_pt_formula (S : Matrix I I ℂ) (u v : Matrix I Unit ℂ)
    (h : Sᴴ*S+u*uᴴ=S*Sᴴ+v*vᴴ) :
    ptFirst (seed S u)=seed Sᴴ v := by
  ext (i | i) (j | j) <;> simp [ptFirst,seed,h]

/-- Exact PSD and equal birank for the two-by-N block construction. -/
theorem seed_PPT_birank (S : Matrix I I ℂ) (u v : Matrix I Unit ℂ)
    (wu wv : Matrix Unit I ℂ) (hu : wu*u=1) (hv : wv*v=1)
    (h : Sᴴ*S+u*uᴴ=S*Sᴴ+v*vᴴ) :
    (seed S u).PosSemidef ∧ (seed S u).rank=Fintype.card I+1 ∧
    (ptFirst (seed S u)).PosSemidef ∧ (ptFirst (seed S u)).rank=Fintype.card I+1 := by
  rw [seed_pt_formula S u v h]
  obtain ⟨hp,hr⟩ := seed_psd_rank S u wu hu
  obtain ⟨hpt,hrt⟩ := seed_psd_rank Sᴴ v wv hv
  exact ⟨hp,hr,hpt,hrt⟩

#print axioms seed_PPT_birank
end LeanSuite.GlueSeed
