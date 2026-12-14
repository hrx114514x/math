import Suite.PPTV23SourceCleanMass

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pathMass_actual_matrix (a : I→I→ℝ) (n : ℕ) (i j : I) :
    pathMass a n i j=((Matrix.of a)^n) i j := by
  induction n generalizing j with
  | zero => simp [pathMass,Matrix.one_apply]
  | succ n ih =>
    simp only [pathMass,pow_succ,Matrix.mul_apply,ih,Matrix.of_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem pathMass_symmetric (a : I→I→ℝ) (symm : ∀ i j,a i j=a j i)
    (n : ℕ) (i j : I) : pathMass a n i j=pathMass a n j i := by
  have h : (Matrix.of a)ᵀ=Matrix.of a := by ext i j; exact symm j i
  have e : ((Matrix.of a)^n)ᵀ=(Matrix.of a)^n := by rw [Matrix.transpose_pow,h]
  rw [pathMass_actual_matrix,pathMass_actual_matrix]
  exact (congrFun (congrFun e i) j).symm

theorem resetPathMass_symmetric (a b : I→I→ℝ)
    (ha : ∀ i j,a i j=a j i) (hb : ∀ i j,b i j=b j i) (n : ℕ) (i j : I) :
    resetPathMass a b n i j=resetPathMass a b n j i := by
  have left := pathMass_reset_partition a b n i j
  have right := pathMass_reset_partition a b n j i
  rw [pathMass_symmetric a ha n i j] at left
  have same := pathMass_symmetric (fun i j => a i j+b i j) (fun i j => by dsimp only; rw [ha i j,hb i j]) n i j
  linarith

variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

theorem sourceWalkReset_symmetric (i j : W) : sourceWalkIsReset i j=sourceWalkIsReset j i := by
  cases i <;> cases j <;> rfl

theorem cleanUniformizedRate_symmetric (q : W→W→ℝ) (qs : ∀ i j,q i j=q j i) (c : ℝ) (i j : W) :
    cleanUniformizedRate q sourceWalkIsReset c i j=cleanUniformizedRate q sourceWalkIsReset c j i := by
  by_cases h : i=j
  · subst j
    rfl
  · simp [cleanUniformizedRate,sourceWalkReset_symmetric i j,qs i j,h,Ne.symm h]

theorem resetUniformizedRate_symmetric (q : W→W→ℝ) (qs : ∀ i j,q i j=q j i) (c : ℝ) (i j : W) :
    resetUniformizedRate q sourceWalkIsReset c i j=resetUniformizedRate q sourceWalkIsReset c j i := by
  simp [resetUniformizedRate,sourceWalkReset_symmetric i j,qs i j]

theorem sourceWalkMark_symmetric (K : ℕ) (i j : W) : sourceWalkMark K i j ↔ sourceWalkMark K j i := by
  cases i <;> cases j <;> simp [sourceWalkMark,or_comm]

theorem sourceUnmarkedRate_symmetric (K : ℕ) (q : W→W→ℝ) (qs : ∀ i j,q i j=q j i) (c : ℝ) (i j : W) :
    sourceUnmarkedRate K q c i j=sourceUnmarkedRate K q c j i := by
  simp [sourceUnmarkedRate,sourceWalkMark_symmetric K i j,cleanUniformizedRate_symmetric q qs c i j]

theorem source_scalar_masses_symmetric (K : ℕ) (q : W→W→ℝ) (qs : ∀ i j,q i j=q j i) (c t : ℝ) (i j : W) :
    unmarkedContinuousMass (sourceUnmarkedRate K q c) c t i j =
      unmarkedContinuousMass (sourceUnmarkedRate K q c) c t j i ∧
    resetContinuousMass q sourceWalkIsReset c t i j=resetContinuousMass q sourceWalkIsReset c t j i := by
  constructor
  · unfold unmarkedContinuousMass
    congr 1
    funext k
    rw [pathMass_symmetric _ (sourceUnmarkedRate_symmetric K q qs c) k i j]
  · unfold resetContinuousMass
    congr 1
    funext k
    rw [resetPathMass_symmetric _ _ (cleanUniformizedRate_symmetric q qs c)
      (resetUniformizedRate_symmetric q qs c) k i j]

#print axioms source_scalar_masses_symmetric
end
end LeanSuite.PPTSlot
