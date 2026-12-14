import Suite.PrattV14WeightedContinuation
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {α : Type*} [Fintype α]

/-- Total weight of exactly j blocks, not a cutoff mass. -/
def exactBlockLevel (K : α→α→ℝ) : ℕ→α→ℝ
  | 0,_ => 1
  | j+1,q => ∑ r,K q r*exactBlockLevel K j r

theorem exactBlockLevel_nonneg (K : α→α→ℝ) (hK : ∀ q r,0≤K q r) (j : ℕ) (q : α) :
    0≤exactBlockLevel K j q := by
  induction j generalizing q with
  | zero => simp [exactBlockLevel]
  | succ j ih =>
      exact Finset.sum_nonneg (fun r _ => mul_nonneg (hK q r) (ih r))

theorem blockMass_eq_partial_levels (K : α→α→ℝ) (j : ℕ) (q : α) :
    blockMass K j q = ∑ n∈Finset.range (j+1),exactBlockLevel K n q := by
  induction j generalizing q with
  | zero => simp [blockMass,exactBlockLevel]
  | succ j ih =>
      rw [blockMass]
      simp_rw [ih,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_range_succ',exactBlockLevel]
      exact add_comm 1 _

/-- All weighted block levels are genuinely summable whenever a
    supersolution-mass estimate is uniform in the finite horizon. -/
theorem exactBlockLevels_summable (K : α→α→ℝ) (hK : ∀ q r,0≤K q r)
    (q : α) (C : ℝ) (h : ∀ N,blockMass K N q≤C) :
    Summable (fun n => exactBlockLevel K n q) ∧ (∑' n,exactBlockLevel K n q)≤C := by
  have hN (N : ℕ) : (∑ n∈Finset.range N,exactBlockLevel K n q)≤C := by
    cases N with
    | zero =>
        have H := h 0
        simp only [blockMass] at H
        simp only [Finset.range_zero,Finset.sum_empty]
        exact zero_le_one.trans H
    | succ N => rw [← blockMass_eq_partial_levels]; exact h N
  exact ⟨summable_of_sum_range_le (fun n=>exactBlockLevel_nonneg K hK n q) hN,
    Real.tsum_le_of_sum_range_le (fun n=>exactBlockLevel_nonneg K hK n q) hN⟩

theorem exactBlockLevels_two_tilts (K J : α → α → ℝ) (low : α → Prop) [DecidablePred low]
    (T : α → ℝ) (L C θ ρ : ℝ)
    (hK : ∀ q r, 0 ≤ K q r)
    (hT : ∀ q, 0 < T q) (hTL : ∀ q, low q → T q ≤ L)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hJ : ∀ q, low q → (∑ r ∈ Finset.univ.filter low,J q r) ≤ θ)
    (hTilt : ∀ q r, low q → low r → K q r = J q r*T r/T q)
    (hCross : ∀ q, low q → (∑ r ∈ Finset.univ.filter (fun r => ¬low r), K q r) ≤ C)
    (hNoBack : ∀ q r, ¬low q → low r → K q r=0)
    (hHigh : ∀ q, ¬low q → (∑ r ∈ Finset.univ.filter (fun r => ¬low r),K q r) ≤ ρ)
    (q : α) :
    Summable (fun n => exactBlockLevel K n q) ∧
      (∑' n, exactBlockLevel K n q) ≤
        if low q then (L/T q)*(1+C/(1-ρ))/(1-θ) else 1/(1-ρ) :=
  exactBlockLevels_summable K hK q _ (fun N =>
    blockMass_two_tilts K J low T L C θ ρ hK hT hTL hL hC hθ₀ hθ hρ₀ hρ hJ hTilt hCross
      hNoBack hHigh N q)

#print axioms blockMass_eq_partial_levels
#print axioms exactBlockLevels_two_tilts
end
end Pratt
