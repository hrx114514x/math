import Suite.PPTV23ReversiblePathSeries

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)

def pathMass (a : I→I→ℝ) : ℕ→I→I→ℝ
  | 0, i, j => if i=j then 1 else 0
  | n+1, i, j => ∑ k,a k j * pathMass a n i k

def resetPathMass (a b : I→I→ℝ) : ℕ→I→I→ℝ
  | 0, _, _ => 0
  | n+1, i, j => ∑ k, ((a k j + b k j) * resetPathMass a b n i k + b k j * pathMass a n i k)

theorem stepPath_clean_trace (a : I→I→ℝ) (G : I→I→L)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (n : ℕ) (i j : I) (X : M) :
    ((stepPathBlocks (fun i j => (a i j:ℂ)•G i j) n i j) X).trace =
      (pathMass a n i j:ℂ)*X.trace := by
  induction n generalizing j with
  | zero => by_cases h : i=j <;> simp [h,stepPathBlocks,pathMass]
  | succ n ih =>
    simp only [stepPathBlocks,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,gt,ih,pathMass,Complex.ofReal_sum,Complex.ofReal_mul,
      Finset.sum_mul,mul_assoc]

theorem resetPathMass_nonneg (a b : I→I→ℝ)
    (ha : ∀ i j,0≤a i j) (hb : ∀ i j,0≤b i j) (n : ℕ) (i j : I) :
    0≤pathMass a n i j ∧ 0≤resetPathMass a b n i j := by
  induction n generalizing j with
  | zero => by_cases h : i=j <;> simp [h,pathMass,resetPathMass]
  | succ n ih =>
    exact ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (ha k j) (ih k).1),
      Finset.sum_nonneg (fun k _ => add_nonneg
        (mul_nonneg (add_nonneg (ha k j) (hb k j)) (ih k).2)
        (mul_nonneg (hb k j) (ih k).1))⟩

theorem stepPath_reset_absorption (a b : I→I→ℝ) (G : I→I→L)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (gu : ∀ i j,G i j 1=1)
    (n : ℕ) (i j : I) :
    stepPathBlocks (fun i j => (a i j:ℂ)•G i j + (b i j:ℂ)•D) n i j =
      stepPathBlocks (fun i j => (a i j:ℂ)•G i j) n i j +
        (resetPathMass a b n i j:ℂ)•D := by
  induction n generalizing j with
  | zero => simp [stepPathBlocks,resetPathMass]
  | succ n ih =>
    simp only [stepPathBlocks]
    rw [resetPathMass,Complex.ofReal_sum,Finset.sum_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    let C := stepPathBlocks (fun i j => (a i j:ℂ)•G i j) n i k
    let α := pathMass a n i k
    let β := resetPathMass a b n i k
    have hz : LinearMap.comp D C = (α:ℂ) • D := by
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply,LinearMap.smul_apply,depolarizeMap_apply,smul_smul]
      rw [show (C X).trace=(α:ℂ)*X.trace from stepPath_clean_trace a G gt n i k X]
      congr 1
      ring
    rw [ih k]
    change (((a k j:ℂ)•G k j+(b k j:ℂ)•D).comp (C+(β:ℂ)•D)) = _
    simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,
      hz,depolarize_absorbed _ (gu k j),depolarize_idempotent,smul_smul,Complex.ofReal_add,Complex.ofReal_mul]
    module

#print axioms stepPath_reset_absorption
end
end LeanSuite.PPTSlot
