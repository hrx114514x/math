import Suite.PrattResumePressureCriticalAbscissa
import Mathlib.Analysis.SpecificLimits.Normed

namespace Pratt
open scoped BigOperators
noncomputable section

def prattCriticalTailTerm (σ : ℝ) (h p : ℕ) : ℝ :=
  if h≤height p then prattCriticalMomentTerm 0 σ p else 0

def prattCriticalTailMass (σ : ℝ) (h : ℕ) : ℝ :=
  ∑' p,prattCriticalTailTerm σ h p

theorem prattCriticalTailTerm_nonneg (σ : ℝ) (h p : ℕ) :
    0≤prattCriticalTailTerm σ h p := by
  unfold prattCriticalTailTerm
  split
  · exact prattCriticalMomentTerm_nonneg 0 σ p
  · exact le_rfl

theorem prattCriticalTail_exact_term (t σ : ℝ) (p : ℕ) :
    prattCriticalMomentTerm t σ p
      = Real.exp (t*height p) * prattCriticalTailTerm σ (height p) p := by
  classical
  simp only [prattCriticalTailTerm,le_rfl,if_true,prattCriticalMomentTerm]
  split
  · simp only [zero_mul,Real.exp_zero,div_eq_mul_inv,mul_one,one_mul]
  · exact (mul_zero _).symm

/-- Exact layer summation for the real prime-height weight. The input
is the manuscript's global tail D_σ bound on the actual infinite
prime family, not a per-terminal or finite surrogate. -/
theorem prattCriticalMoment_summable_of_tail (t δ σ C : ℝ) (hδ : 0<δ)
    (hD : ∀ h, Summable (prattCriticalTailTerm σ h))
    (hbound : ∀ h : ℕ, prattCriticalTailMass σ h≤ C*Real.exp (-(t+δ)*h)) :
    Summable (prattCriticalMomentTerm t σ) := by
  classical
  have e0 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
  have hg : Summable (fun h : ℕ => C*Real.exp (-δ)^h) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le e0).mul_left C
  apply summable_of_sum_le (c:=∑' h : ℕ,C*Real.exp (-δ)^h)
    (prattCriticalMomentTerm_nonneg t σ)
  intro T
  let H := T.sup height+1
  calc
    _ ≤ ∑ p∈T, ∑ h∈Finset.range H,Real.exp (t*h)*prattCriticalTailTerm σ h p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [prattCriticalTail_exact_term]
      apply Finset.single_le_sum (f:=fun h : ℕ=>Real.exp (t*h)*prattCriticalTailTerm σ h p)
      · intro h _
        exact mul_nonneg (Real.exp_pos _).le (prattCriticalTailTerm_nonneg _ _ _)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
    _ = ∑ h∈Finset.range H,Real.exp (t*h)*(∑ p∈T,prattCriticalTailTerm σ h p) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ h∈Finset.range H,Real.exp (t*h)*prattCriticalTailMass σ h := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left ((hD h).sum_le_tsum _ (fun p _=>
        prattCriticalTailTerm_nonneg σ h p)) (Real.exp_pos _).le
    _ ≤ ∑ h∈Finset.range H,C*Real.exp (-δ)^h := by
      apply Finset.sum_le_sum
      intro h _
      calc
        _ ≤ Real.exp (t*h)*(C*Real.exp (-(t+δ)*h)) :=
          mul_le_mul_of_nonneg_left (hbound h) (Real.exp_pos _).le
        _ = C*Real.exp (-δ)^h := by
          rw [show Real.exp (t*h)*(C*Real.exp (-(t+δ)*h)) =
              C*(Real.exp (t*h)*Real.exp (-(t+δ)*h)) by ring,
            ←Real.exp_add,←Real.exp_nat_mul]
          congr 2 <;> ring
    _ ≤ _ := hg.sum_le_tsum _ (fun h _ => by
      have C0 : 0≤C := by
        have h0 := hbound 0
        simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at h0
        exact (tsum_nonneg fun p=>prattCriticalTailTerm_nonneg σ 0 p).trans h0
      positivity)

#print axioms prattCriticalMoment_summable_of_tail
end
end Pratt
