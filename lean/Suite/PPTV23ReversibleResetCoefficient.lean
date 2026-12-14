import Suite.PPTV23ReversibleWalkMass

namespace LeanSuite.PPTSlot
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def resetContinuousMass (q : I→I→ℝ) (reset : I→I→Bool) (c t : ℝ) (i j : I) : ℝ :=
  ∑' n, poissonWeight (c*t) n *
    resetPathMass (cleanUniformizedRate q reset c) (resetUniformizedRate q reset c) n i j

theorem resetContinuousMass_summable (q : I→I→ℝ) (reset : I→I→Bool) (c t : ℝ)
    (hc : 0<c) (ht : 0≤t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c) (i j : I) :
    Summable (fun n => poissonWeight (c*t) n *
      resetPathMass (cleanUniformizedRate q reset c) (resetUniformizedRate q reset c) n i j) := by
  apply Summable.of_nonneg_of_le _ _ (poissonWeight_summable (c*t))
  · intro n
    exact mul_nonneg (poissonWeight_nonneg _ (mul_nonneg hc.le ht) n)
      (uniformized_pathMass_split_bounds q reset c hc hq hu n i j).2.1
  · intro n
    have H := uniformized_pathMass_split_bounds q reset c hc hq hu n i j
    exact mul_le_of_le_one_right (poissonWeight_nonneg _ (mul_nonneg hc.le ht) n)
      (by linarith [H.1,H.2.2])

theorem reversible_clean_part_HasSum (q : I→I→ℝ) (G : I→I→L) (reset : I→I→Bool) (d c t : ℝ)
    (hc : 0<c) (ht : 0≤t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (gR : ∀ i j,reset i j=true → G i j=D)
    (gdiag : ∀ i,reset i i=false → G i i=LinearMap.id)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (gu : ∀ i j,G i j 1=1) (i j : I) :
    let a := cleanUniformizedRate q reset c
    let F := cleanUniformizedChannel G
    HasSum (fun n : ℕ => poissonWeight (c*t) n • J (stepPathBlocks (fun i j => (a i j:ℂ)•F i j) n i j))
      (J (reversibleReadout q G d t i j) - resetContinuousMass q reset c t i j • J D) := by
  dsimp only
  have h := reversibleReadout_clean_reset_HasSum q G reset d c t hc.ne' gR gdiag gt gu i j
  dsimp only at h
  have k := (resetContinuousMass_summable q reset c t hc ht hq hu i j).hasSum.smul_const (J D)
  change HasSum (fun n => (_*_)•J D) (resetContinuousMass q reset c t i j • J D) at k
  have z := h.sub k
  convert z using 1
  funext n
  let w := poissonWeight (c*t) n
  let b := resetPathMass (cleanUniformizedRate q reset c) (resetUniformizedRate q reset c) n i j
  let C := J (stepPathBlocks (fun i j => (cleanUniformizedRate q reset c i j:ℂ)•cleanUniformizedChannel G i j) n i j)
  change w•C = w•(C+b•J D)-(w*b)•J D
  rw [smul_add,mul_smul,add_sub_cancel_right]

#print axioms reversible_clean_part_HasSum
end
end LeanSuite.PPTSlot
