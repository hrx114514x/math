import Suite.GlueV11Coordinates
import Mathlib.Data.Matrix.Rank

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

theorem localCongr_add (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (X Y : Matrix (J × K) (J × K) ℂ) :
    localCongr A B (X+Y) = localCongr A B X+localCongr A B Y := by
  simp only [localCongr,Matrix.mul_add,Matrix.add_mul]

theorem localCongr_smul (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (c : ℂ) (X : Matrix (J × K) (J × K) ℂ) :
    localCongr A B (c • X) = c • localCongr A B X := by
  simp only [localCongr,Matrix.mul_smul,Matrix.smul_mul]

theorem localCongr_rank_le (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (X : Matrix (J × K) (J × K) ℂ) :
    (localCongr A B X).rank ≤ X.rank := by
  unfold localCongr
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem localCongr_rank (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) :
    (localCongr A B X).rank = X.rank := by
  apply le_antisymm (localCongr_rank_le A B X)
  have h := localCongr_rank_le Ai Bi (localCongr A B X)
  rwa [localCongr_comp,hA,hB,localCongr_id] at h

theorem localCongr_pt_rank (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) :
    (localPT (localCongr A B X)).rank = (localPT X).rank := by
  rw [localPT_congr]
  have h : Ai.map star * A.map star = 1 := by
    change Ai.map (starRingEnd ℂ) * A.map (starRingEnd ℂ) = 1
    rw [← Matrix.map_mul,hA]
    exact Matrix.map_one (starRingEnd ℂ) (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))
  exact localCongr_rank _ _ (Ai.map star) Bi h hB _

def localExtreme {J K : Type} [Fintype J] [Fintype K]
    (X : Matrix (J × K) (J × K) ℂ) : Prop :=
  ∀ Y Z : Matrix (J × K) (J × K) ℂ, Y+Z=X → Y.PosSemidef → Z.PosSemidef →
    (localPT Y).PosSemidef → (localPT Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ)•X

/-- Noninvertible rectangular local embeddings with left inverses are
allowed. Every *ambient* PPT decomposition of the embedded operator
automatically lives on the image, not merely its compression. -/
theorem localCongr_extreme (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) (hX : localExtreme X) :
    localExtreme (localCongr A B X) := by
  classical
  intro Y Z hYZ hY hZ hYt hZt
  have hPull : localCongr Ai Bi (Y+Z) = X := by
    rw [hYZ,localCongr_comp,hA,hB,localCongr_id]
  have ⟨pY,pYt⟩ := localCongr_ppt Ai Bi hY hYt
  have ⟨pZ,pZt⟩ := localCongr_ppt Ai Bi hZ hZt
  rw [localCongr_add] at hPull
  obtain ⟨r,hr,e⟩ := hX _ _ hPull pY pZ pYt pZt
  let S := A ⊗ₖ B
  let T := Ai ⊗ₖ Bi
  have hTS : T*S = 1 := by
    dsimp only [T,S]
    rw [← Matrix.mul_kronecker_mul,hA,hB,Matrix.one_kronecker_one]
  have hFix : (S*T)*(Y+Z) = Y+Z := by
    rw [hYZ]
    change (S*T)*(S*X*Sᴴ) = S*X*Sᴴ
    have hs : S*T*S=S := by rw [Matrix.mul_assoc,hTS]; simp
    calc
      _ = ((S*T)*S)*X*Sᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]
  have q := LeanSuite.Glue55.psd_summand_compression hY hZ S T hFix
  have w : localCongr A B (localCongr Ai Bi Y) = Y := q
  rw [e,localCongr_smul] at w
  exact ⟨r,hr,w.symm⟩

theorem localCongr_product_range (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) {v : (J × K) → ℂ} (hv : v ∈ LinearMap.range X.mulVecLin) :
    (A ⊗ₖ B) *ᵥ v ∈ LinearMap.range (localCongr A B X).mulVecLin := by
  let S := A ⊗ₖ B
  let T := Ai ⊗ₖ Bi
  have hTS : T*S = 1 := by
    dsimp only [T,S]
    rw [← Matrix.mul_kronecker_mul,hA,hB,Matrix.one_kronecker_one]
  have hTT := congrArg Matrix.conjTranspose hTS
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at hTT
  obtain ⟨w,hw⟩ := hv
  refine ⟨Tᴴ *ᵥ w,?_⟩
  change (S*X*Sᴴ)*ᵥ(Tᴴ *ᵥ w) = S *ᵥ v
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hTT, mul_one,
    ← Matrix.mulVec_mulVec]
  exact congrArg (fun a => S *ᵥ a) hw

#print axioms localCongr_extreme
#print axioms localCongr_pt_rank
end LeanSuite.GlueV10
