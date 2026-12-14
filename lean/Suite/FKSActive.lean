import Suite.FKSVariation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem bilinear_pointMass (edges : E → Finset V) (a b : E → ℝ) :
    (∑ v, pointMass edges a v * pointMass edges b v) =
    ∑ e, ∑ f, overlap edges e f * a e * b f := by
  unfold pointMass
  calc
    _ = ∑ v, ∑ e, ∑ f, (incidence edges v e * a e) * (incidence edges v f * b f) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ e, ∑ v, ∑ f, (incidence edges v e * a e) * (incidence edges v f * b f) := Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ v, (incidence edges v e * a e) * (incidence edges v f * b f) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [overlap_dot, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- The active-cap case of Section 4, on a genuinely intersecting family.
Using the unnormalized split avoids dividing by either group's mass. -/
theorem active_cap_moment_bound (edges : E → Finset V) (μ : E → ℝ)
    (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : (∑ e, μ e) = 1)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty) (v₀ : V) (c : ℝ)
    (hcap : pointMass edges μ v₀ = c) :
    (1-c)*(3*c-1) ≤ Moments edges μ - 1 := by
  let a (e : E) : ℝ := if v₀ ∈ edges e then μ e else 0
  let b (e : E) : ℝ := if v₀ ∈ edges e then 0 else μ e
  have ha0 (e) : 0 ≤ a e := by unfold a; split <;> simp [hμ0]
  have hb0 (e) : 0 ≤ b e := by unfold b; split <;> simp [hμ0]
  have hab (e) : a e + b e = μ e := by unfold a b; split <;> simp_all
  have hac : (∑ e, a e) = c := by
    rw [← hcap]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : v₀ ∈ edges e <;> simp [a,incidence,he]
  have hbc : (∑ e, b e) = 1-c := by
    have h : (∑ e, a e) + ∑ e, b e = 1 := by
      have he : (∑ e, (a e+b e)) = 1 := by simp_rw [hab,hμ1]
      simpa only [Finset.sum_add_distrib] using he
    linarith only [h,hac]
  have ha_pivot : pointMass edges a v₀ = c := by
    rw [← hac]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : v₀ ∈ edges e <;> simp [a,incidence,he]
  have hb_pivot : pointMass edges b v₀ = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : v₀ ∈ edges e <;> simp [b,incidence,he]
  have hp_split (v : V) : pointMass edges a v + pointMass edges b v = pointMass edges μ v := by
    unfold pointMass
    calc
      _ = ∑ e, incidence edges v e * (a e + b e) := by
        simp only [mul_add,Finset.sum_add_distrib]
      _ = _ := by simp_rw [hab]
  have hcross : c*(1-c) ≤ ∑ v, pointMass edges a v * pointMass edges b v := by
    rw [bilinear_pointMass]
    have hp : (∑ e, ∑ f, a e*b f) = c*(1-c) := by
      simp_rw [← Finset.mul_sum, hbc, ← Finset.sum_mul, hac]
    rw [← hp]
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    have ht : (1 : ℝ) ≤ overlap edges e f := by
      unfold overlap
      exact_mod_cast (Finset.card_pos.mpr (hclique e f))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (ha0 e)) (hb0 f)
  let nonpivot := (Finset.univ : Finset V).erase v₀
  have hcross' : c*(1-c) ≤ ∑ v ∈ nonpivot, pointMass edges a v * pointMass edges b v := by
    have hremove := Finset.sum_erase_add (Finset.univ : Finset V)
      (fun v => pointMass edges a v * pointMass edges b v) (Finset.mem_univ v₀)
    simp only [hb_pivot,mul_zero,add_zero] at hremove
    rw [← hremove] at hcross
    exact hcross
  have hsq : 4*(∑ v ∈ nonpivot, pointMass edges a v * pointMass edges b v) ≤
      ∑ v ∈ nonpivot, (pointMass edges μ v)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [← hp_split]
    nlinarith [sq_nonneg (pointMass edges a v - pointMass edges b v)]
  have hremove := Finset.sum_erase_add (Finset.univ : Finset V)
    (fun v => (pointMass edges μ v)^2) (Finset.mem_univ v₀)
  change (∑ v ∈ nonpivot, (pointMass edges μ v)^2) + (pointMass edges μ v₀)^2 = Moments edges μ at hremove
  rw [hcap] at hremove
  nlinarith only [hcross',hsq,hremove]

end
end FKS
