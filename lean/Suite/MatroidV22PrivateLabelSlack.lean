import Suite.MatroidV22PrivateOverlapMoment

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Ordinary slot slack bound for each literal clique label, as required
in both the heavy product and prescribed-label arguments. -/
theorem private_clique_label_slot_slack
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ b∈A,0≤x b)
    (a : E) (hMeet : ∀ b∈A,(ed a∩ed b).Nonempty)
    (p : V → ℝ) (hP : ∀ v,p v=rankLoad x (A.filter (fun b => v∈ed b))) :
    (∑ v∈ed a,(1-p v))≤((ed a).card:ℝ)-rankLoad x A := by
  classical
  have hVol : (∑ v∈ed a,p v) =
      ∑ b∈A,x b*((ed a∩ed b).card:ℝ) := by
    simp_rw [hP,rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter,show (ed a).filter (fun v => v∈ed b)=ed a∩ed b by ext v; simp,
      Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hLow : rankLoad x A≤∑ v∈ed a,p v := by
    rw [hVol]
    exact Finset.sum_le_sum (fun b hb => by
      have hOne : (1:ℝ)≤(ed a∩ed b).card := by
        exact_mod_cast Finset.card_pos.mpr (hMeet b hb)
      simpa using mul_le_mul_of_nonneg_left hOne (hx b hb))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact sub_le_sub_left hLow _

#print axioms private_clique_label_slot_slack
end
end MatroidBounds
