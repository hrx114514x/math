import Suite.PPTV15CompactWeight
import Suite.PPTActivationProjectionGap

namespace LeanSuite.PPTSlot
open scoped BigOperators InnerProductSpace
noncomputable section
open PPTActivationProjectionGap
variable {I X Y : Type} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [ProperSpace Y]

theorem finite_anchor_projected_bound (P : I→X→L[ℂ] X) (pP : ∀ i, IsProjection (P i))
    (S : Finset I) (a : I→X) (ha : ∀ i∈S, P i (a i)=a i) (x : X) :
    ‖@inner ℂ X _ (∑ i∈S,a i) x‖^2 ≤
      (∑ i∈S, ‖a i‖^2)*(∑ i∈S, ‖P i x‖^2) := by
  have e (i : I) (hi : i∈S) : @inner ℂ X _ (a i) x = @inner ℂ X _ (a i) (P i x) := by
    have e := ContinuousLinearMap.adjoint_inner_right (P i) (a i) x
    rw [(pP i).1,ha i hi] at e
    exact e.symm
  have b : ‖@inner ℂ X _ (∑ i∈S,a i) x‖ ≤ ∑ i∈S, ‖a i‖*‖P i x‖ := by
    rw [sum_inner]
    calc
      _ ≤ ∑ i∈S, ‖@inner ℂ X _ (a i) x‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [e i hi]
        exact norm_inner_le_norm _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖P i x‖))

/-- The source witness on all product vectors with a unit Bob factor,
for genuine finite-dimensional orthogonal projections. Covers are
actual decompositions of the anchor into the active projected spaces. -/
theorem actual_product_witness_unit
    (P : I→X→L[ℂ] X) (Q : I→Y→L[ℂ] Y)
    (pP : ∀ i, IsProjection (P i)) (pQ : ∀ i, IsProjection (Q i))
    (α : X) (hy : (Metric.sphere (0:Y) 1).Nonempty)
    (G : Finset (Finset I)) (a : Finset I→I→X)
    (ha : ∀ S∈G, ∑ i∈S,a S i=α)
    (hp : ∀ S∈G, ∀ i∈S, P i (a S i)=a S i)
    (hc : ∀ y : Y, ‖y‖=1 → ∃ S∈G, ∀ i∈S, Q i y≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ y : Y, ‖y‖=1 → ∀ x : X,
      c*‖@inner ℂ X _ α x‖^2 ≤ ∑ i, ‖Q i y‖^2*‖P i x‖^2 := by
  let C : ℝ := 1+∑ S∈G, ∑ i∈S, ‖a S i‖^2
  have Cpos : 0<C := by
    have hh : 0≤∑ S∈G, ∑ i∈S, ‖a S i‖^2 :=
      Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp only [C]
    linarith
  have loc (S : Finset I) (hs : S∈G) (x : X) :
      ‖@inner ℂ X _ α x‖^2≤C*∑ i∈S, ‖P i x‖^2 := by
    have b := finite_anchor_projected_bound P pP S (a S) (hp S hs) x
    rw [ha S hs] at b
    apply b.trans (mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have h := Finset.single_le_sum (f := fun T : Finset I => ∑ i∈T, ‖a T i‖^2)
      (fun T _ => Finset.sum_nonneg fun i _ => sq_nonneg _) hs
    dsimp only [C]
    linarith
  have hS := compact_uniform_weighted_witness (Metric.sphere (0:Y) 1) (isCompact_sphere _ _) hy
    G (fun i y => ‖Q i y‖^2)
    (fun i => ((Q i).continuous.norm.pow 2)) (fun i y => sq_nonneg _)
    (fun i y h => by
      have n : ‖y‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using h
      have b := projection_contract (Q i) (pQ i) y
      rw [n] at b
      simpa using pow_le_pow_left₀ (norm_nonneg _) b 2)
    (fun y h => by
      have n : ‖y‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using h
      obtain ⟨S,hs,hN⟩ := hc y n
      exact ⟨S,hs,fun i hi => pow_pos (norm_pos_iff.mpr (hN i hi)) _⟩)
    (fun i x => ‖P i x‖^2) (fun i x => sq_nonneg _)
    (fun x => ‖@inner ℂ X _ α x‖^2) C Cpos loc
  obtain ⟨c,hc',hh⟩ := hS
  exact ⟨c,hc',fun y hy x => hh y (by simpa [Metric.mem_sphere,dist_zero_right] using hy) x⟩

#print axioms actual_product_witness_unit
end
end LeanSuite.PPTSlot
