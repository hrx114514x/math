import Suite.FKSGram

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]

/-- A finite label map with pairwise intersecting fibers. -/
def CliquePartition (edges : E → Finset V) (label : E → C) : Prop :=
  ∀ e f, label e = label f → (edges e ∩ edges f).Nonempty

def cliqueMass (label : E → C) (y : E → ℝ) (c : C) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => label e = c), y e

/-- The within-part meeting sum really is the sum of squared clique masses
when the classes are pairwise intersecting. Empty labels contribute zero. -/
theorem within_meeting_eq_clique_squares (edges : E → Finset V)
    (x : E → ℝ) (label : E → C) (h : CliquePartition edges label) :
    (∑ e, ∑ f, if label e = label f then meetingTerm edges x e f else 0) =
      ∑ c, (cliqueMass label (edgeMass edges x) c)^2 := by
  classical
  let y := edgeMass edges x
  have he (e f : E) : (if label e = label f then meetingTerm edges x e f else 0) =
      ∑ c : C, if label e = c ∧ label f = c then y e * y f else 0 := by
    by_cases hh : label e = label f
    · rw [if_pos hh, meetingTerm, if_pos (h e f hh)]
      have ht (c : C) : (label e = c ∧ label f = c) ↔ label e = c := by rw [← hh]; simp
      simp_rw [ht]
      rw [Finset.sum_eq_single (label e)]
      · simp [y]
      · intro b _ hb
        rw [if_neg (fun h => hb h.symm)]
      · exact fun hb => (hb (Finset.mem_univ _)).elim
    · rw [if_neg hh]
      symm
      apply Finset.sum_eq_zero
      intro c _
      have hc : ¬ (label e = c ∧ label f = c) := fun hp => hh (hp.1.trans hp.2.symm)
      simp [hc]
  simp_rw [he]
  calc
    _ = ∑ e : E, ∑ c : C, ∑ f : E,
        if label e = c ∧ label f = c then y e * y f else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ c : C, ∑ e : E, ∑ f : E,
        if label e = c ∧ label f = c then y e * y f else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [pow_two]
      unfold cliqueMass
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      simp_rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hh : label e = c <;> simp [hh,y]

end
end FKS
