import Suite.FKSEqualityGapLaw
import Suite.FKSRetainBudgetTieAverage

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem BlockerAssignment.average_over_actual_ties_gap (a : BlockerAssignment ed h s)
    (x : E → ℝ) (edMass B0 alpha : ℝ) (p : Finset E → ℝ) (ρ : (E → Option V) → Finset E → ℝ)
    (hmin : ∀ e, 1 ≤ (ed e).card)
    (h : ∀ c ∈ a.allTieChoices, B0 + a.partitionGap c x ≤ ((s.card:ℝ)-edMass)/3 +
        (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/alpha + ∑ t, p t*ρ c t) :
    B0 + a.meanGap x ≤ ((s.card:ℝ)-edMass)/3 +
      (∑ t, p t * (∑ e ∈ t, ordinaryChoiceMean a e))/alpha +
      ∑ t, p t * a.tieResidualMean ρ t := by
  classical
  let n : ℝ := a.allTieChoices.card
  let F (c : E → Option V) (t : Finset E) := ∑ e ∈ t, a.retainedOrdinary c e
  have hn : 0 < n := by
    change (0:ℝ) < ((a.allTieChoices.card : ℕ):ℝ)
    exact_mod_cast a.allTieChoices_nonempty.card_pos
  have H := Finset.sum_le_sum h
  have HL : (∑ c ∈ a.allTieChoices, (B0 + a.partitionGap c x)) =
      n*(B0+a.meanGap x) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_add]
    have HG : n*a.meanGap x = ∑ c ∈ a.allTieChoices, a.partitionGap c x := by
      unfold BlockerAssignment.meanGap
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
    rw [HG]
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
  change B0 + a.meanGap x ≤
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

#print axioms BlockerAssignment.average_over_actual_ties_gap
end
end FKS
