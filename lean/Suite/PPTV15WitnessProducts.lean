import Suite.PPTV15WitnessGeometry

namespace LeanSuite.PPTSlot
open scoped BigOperators InnerProductSpace
noncomputable section
open PPTActivationProjectionGap
variable {I X Y F : Type} [Fintype I] [DecidableEq I] [Fintype F]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [ProperSpace Y]

/-- Actual norm inequality for arbitrary finite nonnegative mixtures
of product terms, not merely normalized product vectors. This is the
witness evaluated on the defining finite sums in the separable cone. -/
theorem actual_product_witness_mixtures
    (P : I→X→L[ℂ] X) (Q : I→Y→L[ℂ] Y)
    (pP : ∀ i, IsProjection (P i)) (pQ : ∀ i, IsProjection (Q i))
    (α : X) (hy : (Metric.sphere (0:Y) 1).Nonempty)
    (G : Finset (Finset I)) (a : Finset I→I→X)
    (ha : ∀ S∈G, ∑ i∈S,a S i=α)
    (hp : ∀ S∈G, ∀ i∈S, P i (a S i)=a S i)
    (hc : ∀ y : Y, ‖y‖=1 → ∃ S∈G, ∀ i∈S, Q i y≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ (x : F→X) (y : F→Y) (w : F→ℝ), (∀ p, 0≤w p) →
      c * (∑ p, w p * (‖y p‖^2 * ‖@inner ℂ X _ α (x p)‖^2)) ≤
      ∑ p, w p * (∑ i, ‖Q i (y p)‖^2*‖P i (x p)‖^2) := by
  obtain ⟨c,cp,h⟩ := actual_product_witness_unit P Q pP pQ α hy G a ha hp hc
  refine ⟨c,cp,fun x y w hw => ?_⟩
  have hraw (x : X) (y : Y) :
      c*(‖y‖^2*‖@inner ℂ X _ α x‖^2) ≤ ∑ i, ‖Q i y‖^2*‖P i x‖^2 := by
    by_cases e : y=0
    · simp [e]
    · let r : ℝ := ‖y‖
      have rp : 0<r := norm_pos_iff.mpr e
      let t : Y := ((r⁻¹:ℝ):ℂ) • y
      have tn : ‖t‖=1 := by
        simp only [t,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
        exact inv_mul_cancel₀ (ne_of_gt rp)
      have yy : y=(r:ℂ) • t := by
        dsimp only [t]
        rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt rp),Complex.ofReal_one,one_smul]
      have hh := mul_le_mul_of_nonneg_left (h t tn x) (sq_nonneg r)
      have ei (i : I) : ‖Q i y‖^2*‖P i x‖^2 = r^2*(‖Q i t‖^2*‖P i x‖^2) := by
        rw [yy,(Q i).map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
        ring
      simp_rw [ei,← Finset.mul_sum]
      change c*(r^2*_)≤_
      nlinarith only [hh]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hraw (x p) (y p)) (hw p)

#print axioms actual_product_witness_mixtures
end
end LeanSuite.PPTSlot
