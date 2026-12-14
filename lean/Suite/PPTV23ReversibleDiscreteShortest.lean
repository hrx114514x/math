import Suite.PPTV23SourceReversibleChannelFacts
import Suite.PPTV15DependentBlockPowers

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {N : ℕ} {A : Type} [Fintype A] [DecidableEq A]
local notation "I" => Fin (N+1)
local notation "H" => (fun _ : I => A)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M

theorem dependent_path_no_shortcut (G : I→I→L)
    (zero : ∀ i j,i.val+1<j.val → G i j=0) (n : ℕ) (i j : I)
    (dist : i.val+n+1<j.val) : dependentBlockPow H G n i j=0 := by
  induction n generalizing j with
  | zero => exact zero i j (by omega)
  | succ n ih =>
    rw [dependentBlockPow]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k.val+1<j.val
    · simp [zero k j h]
    · simp [ih k (by omega)]

theorem dependent_path_exact_forward (G : I→I→L) (F : L) (w : ℂ)
    (zero : ∀ i j,i.val+1<j.val → G i j=0)
    (step : ∀ i j,i.val+1=j.val → G i j=w•F)
    (n : ℕ) (i j : I) (dist : i.val+n+1=j.val) :
    dependentBlockPow H G n i j=w^(n+1)•iterPositive F n := by
  induction n generalizing j with
  | zero =>
    have e := step i j (by omega)
    simpa [dependentBlockPow,iterPositive] using e
  | succ n ih =>
    let k : I := ⟨i.val+n+1,by have h := j.isLt; omega⟩
    simp only [dependentBlockPow]
    rw [Finset.sum_eq_single k]
    · rw [step k j (by dsimp [k]; omega),ih k rfl,LinearMap.smul_comp,LinearMap.comp_smul,smul_smul,
        iterPositive]
      congr 1
      simp only [pow_succ']
    · intro z _ ne
      have zne : z.val≠i.val+n+1 := fun he => ne (Fin.ext he)
      by_cases e : z.val<k.val
      · rw [zero z j (by dsimp [k] at e; omega)]
        simp
      · have ez : i.val+n+1<z.val := by dsimp [k] at e; omega
        rw [dependent_path_no_shortcut G zero n i z ez]
        simp
    · intro ne
      exact (ne (Finset.mem_univ _)).elim

#print axioms dependent_path_exact_forward
end
end LeanSuite.PPTSlot
