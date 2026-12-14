import Suite.PPTV23ReversibleAbsorbingPaths

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def cleanUniformizedRate (q : I→I→ℝ) (reset : I→I→Bool) (c : ℝ) (i j : I) : ℝ :=
  (if reset i j then 0 else q i j/c)+(if i=j then 1-sourceExitRate q i/c else 0)

def resetUniformizedRate (q : I→I→ℝ) (reset : I→I→Bool) (c : ℝ) (i j : I) : ℝ :=
  if reset i j then q i j/c else 0

def cleanUniformizedChannel (G : I→I→L) (i j : I) : L :=
  if i=j then LinearMap.id else G i j

theorem uniformized_clean_reset_decomposition (q : I→I→ℝ) (G : I→I→L)
    (reset : I→I→Bool) (c : ℝ)
    (gR : ∀ i j,reset i j=true → G i j=D)
    (gdiag : ∀ i,reset i i=false → G i i=LinearMap.id) (i j : I) :
    uniformizedBlocks q G c i j =
      (cleanUniformizedRate q reset c i j:ℂ)•cleanUniformizedChannel G i j +
      (resetUniformizedRate q reset c i j:ℂ)•D := by
  cases h : reset i j <;> by_cases e : i=j
  · subst j
    simp [uniformizedBlocks,cleanUniformizedRate,resetUniformizedRate,cleanUniformizedChannel,h,gdiag i h,add_smul]
  · simp [uniformizedBlocks,cleanUniformizedRate,resetUniformizedRate,cleanUniformizedChannel,h,e]
  · subst j
    simp [uniformizedBlocks,cleanUniformizedRate,resetUniformizedRate,cleanUniformizedChannel,h,gR i i h,add_comm]
  · simp [uniformizedBlocks,cleanUniformizedRate,resetUniformizedRate,cleanUniformizedChannel,h,e,gR i j h]

/-- Any path with at least one reset contributes only a scalar multiple of the
depolarizing Choi; exact splitting of the literal continuous-time readout. -/
theorem reversibleReadout_clean_reset_HasSum (q : I→I→ℝ) (G : I→I→L)
    (reset : I→I→Bool) (d c t : ℝ) (hc : c≠0)
    (gR : ∀ i j,reset i j=true → G i j=D)
    (gdiag : ∀ i,reset i i=false → G i i=LinearMap.id)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (gu : ∀ i j,G i j 1=1) (i j : I) :
    let a := cleanUniformizedRate q reset c
    let b := resetUniformizedRate q reset c
    let F := cleanUniformizedChannel G
    HasSum (fun n : ℕ => poissonWeight (c*t) n •
      (J (stepPathBlocks (fun i j => (a i j:ℂ)•F i j) n i j) + (resetPathMass a b n i j:ℂ)•J D))
      (J (reversibleReadout q G d t i j)) := by
  dsimp only
  have eq : uniformizedBlocks q G c = fun i j =>
      (cleanUniformizedRate q reset c i j:ℂ)•cleanUniformizedChannel G i j +
      (resetUniformizedRate q reset c i j:ℂ)•D := by
    funext i j
    exact uniformized_clean_reset_decomposition q G reset c gR gdiag i j
  have tt i j X : ((cleanUniformizedChannel G i j) X).trace=X.trace := by
    by_cases h : i=j <;> simp [cleanUniformizedChannel,h,gt]
  have uu i j : (cleanUniformizedChannel G i j) 1=1 := by
    by_cases h : i=j <;> simp [cleanUniformizedChannel,h,gu]
  have z := reversibleReadout_actual_path_series q G d c t hc i j
  rw [eq] at z
  simp_rw [stepPath_reset_absorption _ _ _ tt uu,choi_add_linear,choi_smul_linear] at z
  exact z

#print axioms reversibleReadout_clean_reset_HasSum
end
end LeanSuite.PPTSlot
