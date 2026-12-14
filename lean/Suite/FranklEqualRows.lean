import Suite.FranklOneAxis
import Suite.FranklPivotPrice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklEqualRows
open Finset Real
open scoped Classical
noncomputable section
variable {A : Type*} [DecidableEq A]

/-- A concave logarithmic objective on the coefficient cube has a
vertex with no larger value. This is a finite induction with a positive
offset, not an assumption of a maximizing vertex. -/
theorem round_log_cube (S : Finset A) (c w : A → ℝ) (B : ℝ) (hB : 0 < B)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1) :
    ∃ T ⊆ S, log (B+(T.card : ℝ)) - ∑ i ∈ T, w i ≤
      log (B+∑ i ∈ S, c i) - ∑ i ∈ S, c i*w i := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨hc₀,hc₁⟩ := hc a (mem_insert_self ..)
    have hcS : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1 := fun i hi => hc i (mem_insert_of_mem hi)
    let p := ∑ i ∈ S, c i
    let W := ∑ i ∈ S, c i*w i
    have hp : 0 ≤ p := sum_nonneg (fun i hi => (hcS i hi).1)
    let L := log (B+p)-W
    let R := log (B+1+p)-W-w a
    have hL : 0 < B+p := add_pos_of_pos_of_nonneg hB hp
    have hR : 0 < B+1+p := by linarith
    have hJ := strictConcaveOn_log_Ioi.concaveOn.2
      (show B+p ∈ Set.Ioi 0 from hL) (show B+1+p ∈ Set.Ioi 0 from hR)
      (show 0 ≤ 1-c a by linarith) hc₀ (by ring)
    simp only [smul_eq_mul] at hJ
    have hs : (1-c a)*(B+p)+c a*(B+1+p) = B+(c a+p) := by ring
    rw [hs] at hJ
    have hO : (1-c a)*L+c a*R ≤ log (B+(c a+p))-(c a*w a+W) := by
      dsimp [L,R]
      linarith
    rw [sum_insert ha, sum_insert ha]
    change ∃ T ⊆ insert a S, log (B+↑T.card)-∑ i ∈ T, w i ≤
      log (B+(c a+p))-(c a*w a+W)
    rcases le_total L R with h | h
    · obtain ⟨T,hTS,hT⟩ := ih B hB hcS
      refine ⟨T,fun i hi => mem_insert_of_mem (hTS hi),hT.trans ?_⟩
      change L ≤ _
      have hh := mul_le_mul_of_nonneg_left h hc₀
      linarith
    · obtain ⟨T,hTS,hT⟩ := ih (B+1) (by linarith) hcS
      have hn : a ∉ T := fun h => ha (hTS h)
      refine ⟨insert a T,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (hTS hi)
      · rw [card_insert_of_not_mem hn,sum_insert hn,Nat.cast_add,Nat.cast_one]
        have harg : B+((T.card:ℝ)+1)=B+1+↑T.card := by ring
        rw [harg]
        have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-c a by linarith)
        change log (B+1+↑T.card)-∑ i ∈ T, w i ≤ log (B+1+p)-W at hT
        dsimp [L,R] at hh hO
        linarith

theorem linear_charge_sum (S : Finset ℕ) (c : ℕ → ℝ)
    (hS : ∀ i ∈ S, 1 ≤ i) (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1) :
    (∑ i ∈ S, c i * FranklOneAxis.stepWeight i) ≤ log (1+∑ i ∈ S, c i) := by
  obtain ⟨T,hTS,hT⟩ := round_log_cube S c FranklOneAxis.stepWeight 1 one_pos hc
  have hH := FranklOneAxis.positive_threshold_harmonic_sum T
    (fun i hi => hS i (hTS hi))
  push_cast at hH
  rw [add_comm (T.card : ℝ) 1] at hH
  linarith

/-- The full original scalar charge (including its nonlinear branch) when
all the row weights coincide, for every row count and arbitrary coefficients. -/
theorem equal_rows_scalar (m : ℕ) (c : ℕ → ℝ) (x : ℝ) (hx : 0 < x)
    (hc : ∀ i ∈ Ico 1 m, 0 ≤ c i ∧ c i ≤ 1) :
    log x + ∑ i ∈ Ico 1 m, FranklPivotPrice.charge m i (c i) ≤
      log (x + ∑ i ∈ Ico 1 m, c i*x) := by
  have h := linear_charge_sum (Ico 1 m) c (fun i hi => (mem_Ico.mp hi).1) hc
  have hsum : (∑ i ∈ Ico 1 m, FranklPivotPrice.charge m i (c i)) ≤
      (∑ i ∈ Ico 1 m, c i * FranklOneAxis.stepWeight i) := by
    apply sum_le_sum
    intro i hi
    unfold FranklPivotPrice.charge
    have he : FranklPivotPrice.harmonic i * c i = c i * FranklOneAxis.stepWeight i := by
      rw [mul_comm]
      rfl
    split_ifs
    · exact he.le
    · exact (min_le_left _ _).trans he.le
  rw [← sum_mul, ← one_add_mul (∑ i ∈ Ico 1 m, c i) x]
  have hp : 0 < 1+∑ i ∈ Ico 1 m, c i :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg (fun i hi => (hc i hi).1))
  rw [log_mul hp.ne' hx.ne']
  linarith

end
end FranklEqualRows
#print axioms FranklEqualRows.equal_rows_scalar
