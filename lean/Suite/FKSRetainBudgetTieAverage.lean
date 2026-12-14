import Suite.FKSRetainBudgetExpected
import Suite.FKSPartitionUniform

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

def BlockerAssignment.tieResidualMean (a : BlockerAssignment ed h s)
    (ρ : (E → Option V) → Finset E → ℝ) (t : Finset E) : ℝ :=
  (∑ c ∈ a.allTieChoices, ρ c t)/(a.allTieChoices.card:ℝ)

theorem BlockerAssignment.tieResidualMean_nonneg (a : BlockerAssignment ed h s)
    (ρ : (E → Option V) → Finset E → ℝ)
    (hr : ∀ c t, 0 ≤ ρ c t) (t : Finset E) :
    0 ≤ a.tieResidualMean ρ t :=
  div_nonneg (Finset.sum_nonneg (fun c _ => hr c t)) (by positivity)

theorem BlockerAssignment.ordinary_partition_fee_exact
    (a : BlockerAssignment ed h s) (c : E → Option V) (e : E)
    (he : 1 ≤ (ed e).card) :
    a.retainedOrdinary c e = ordinaryOneChoice a e (c (a.pivot e)) := by
  rw [ordinaryOneChoice_eq_partition]
  unfold BlockerAssignment.retainedOrdinary linearSurcharge
  rw [star_card_surcharge he]

/-- Passing from individually verified partitions to the uniform tie
mean for an actual fixed maximizing first matching. -/
theorem BlockerAssignment.average_over_actual_ties (a : BlockerAssignment ed h s)
    (edMass B0 alpha : ℝ) (p : Finset E → ℝ) (ρ : (E → Option V) → Finset E → ℝ)
    (hmin : ∀ e, 1 ≤ (ed e).card)
    (h : ∀ c ∈ a.allTieChoices, B0 ≤ ((s.card:ℝ)-edMass)/3 +
        (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/alpha + ∑ t, p t*ρ c t) :
    B0 ≤ ((s.card:ℝ)-edMass)/3 +
      (∑ t, p t * (∑ e ∈ t, ordinaryChoiceMean a e))/alpha +
      ∑ t, p t * a.tieResidualMean ρ t := by
  classical
  let n : ℝ := a.allTieChoices.card
  let F (c : E → Option V) (t : Finset E) := ∑ e ∈ t, a.retainedOrdinary c e
  have hn : 0 < n := by
    change (0:ℝ) < ((a.allTieChoices.card : ℕ):ℝ)
    exact_mod_cast a.allTieChoices_nonempty.card_pos
  have H := Finset.sum_le_sum h
  have HL : (∑ _c ∈ a.allTieChoices, B0) = n*B0 := by simp [n,nsmul_eq_mul]
  rw [HL] at H
  have Hfoo (G : (E → Option V) → Finset E → ℝ) :
      (∑ c ∈ a.allTieChoices, ∑ t, p t*G c t) = ∑ t, p t*(∑ c ∈ a.allTieChoices, G c t) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have Hfee (t : Finset E) :
      (∑ c ∈ a.allTieChoices, F c t) / n = ∑ e ∈ t, ordinaryChoiceMean a e := by
    simpa only [F,n,a.ordinary_partition_fee_exact _ _ (hmin _)] using ordinary_given_ST_sum a t
  have Hmean := div_le_div_of_nonneg_right H hn.le
  rw [mul_div_cancel_left₀ _ hn.ne'] at Hmean
  change B0 ≤
    (∑ c ∈ a.allTieChoices, (((s.card:ℝ)-edMass)/3 +
      (∑ t, p t*F c t)/alpha + ∑ t, p t*ρ c t))/n at Hmean
  have HFsum : (∑ c ∈ a.allTieChoices, (∑ t, p t*F c t)/alpha) =
      (∑ t, p t*(∑ c ∈ a.allTieChoices, F c t))/alpha := by
    rw [← Finset.sum_div,Hfoo F]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,HFsum,Hfoo ρ] at Hmean
  have K (A B C : ℝ) : (A+B+C)/n = A/n+B/n+C/n := by ring
  rw [K] at Hmean
  have HC : (∑ _c ∈ a.allTieChoices, (((s.card:ℝ)-edMass)/3))/n = ((s.card:ℝ)-edMass)/3 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn.ne'
  rw [HC] at Hmean
  have HF : ((∑ t, p t*(∑ c ∈ a.allTieChoices,F c t))/alpha)/n =
      (∑ t, p t * ∑ e ∈ t, ordinaryChoiceMean a e)/alpha := by
    rw [div_right_comm,Finset.sum_div]
    simp only [mul_div_assoc,Hfee]
  have HR : (∑ t, p t*(∑ c ∈ a.allTieChoices,ρ c t))/n =
      ∑ t, p t*a.tieResidualMean ρ t := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc,BlockerAssignment.tieResidualMean,n]
  rwa [HF,HR] at Hmean

#print axioms BlockerAssignment.average_over_actual_ties
end
end FKS
