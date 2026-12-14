import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1500000

def prattCenteredMomentRate {β : Type*} (A : β→ℝ→ℝ) (b : ℝ) : Prop :=
  ∃ K : ℝ,0≤K ∧ ∀ g u,0≤u→A g u≤K*(1+u)^(1-b)

/-- The exact bootstrap exponent cascade used in labels.tex. This
    composition does not assume or prove the marked analytic step. -/
theorem pratt_label_bootstrap_iterate {β : Type*} (A : β→ℝ→ℝ)
    (hBase : prattCenteredMomentRate A 0)
    (hStep : ∀ a b : ℝ,0≤a→a<b→b<(1+a)/2→
      prattCenteredMomentRate A a→prattCenteredMomentRate A b)
    (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0≤K ∧ ∀ g u,0≤u→A g u≤K*(1+u)^ε := by
  let a (n : ℕ) := 1-(3/4:ℝ)^n
  have hr : (0:ℝ)<3/4 := by norm_num
  have hr' : (3/4:ℝ)<1 := by norm_num
  have H (n : ℕ) : prattCenteredMomentRate A (a n) := by
    induction n with
    | zero => simpa [a] using hBase
    | succ n ih =>
      have HH : 0<(3/4:ℝ)^n := pow_pos hr _
      have HH' : (3/4:ℝ)^n≤1 := pow_le_one₀ hr.le hr'.le
      have E : a (n+1)=1-(3/4:ℝ)^n*(3/4) := by unfold a; rw [pow_succ]
      apply hStep (a n) (a (n+1)) _ _ _ ih
      · unfold a; linarith
      · rw [E]; unfold a; linarith only [HH]
      · rw [E]; unfold a; linarith only [HH]
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hε hr'
  obtain ⟨K,hK,HK⟩:=H n
  refine ⟨K,hK,fun g u hu=>(HK g u hu).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  unfold a
  linarith only [hn]

#print axioms pratt_label_bootstrap_iterate
end
end Pratt
