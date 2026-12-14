import Suite.MatroidV22PrivateCliqueSlackActual
import Suite.MatroidV22PrivateSquaredOverlap

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Actual distinct/excess intersection budget per label, including the
diagonal. Uses all slot capacities, not a bound on the number of overlap
partners. -/
theorem private_clique_per_label_overlap_budget
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (a : E)
    (K : ℝ) (hK : ((ed a).card:ℝ)=K)
    (hMeet : ∀ b∈A,(ed a∩ed b).Nonempty)
    (hP : ∀ v,rankLoad x (A.filter (fun e => v∈ed e))≤1) :
    (∑ b∈A,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1))≤K-rankLoad x A := by
  classical
  have hEq (b : E) (hb : b∈A) :
      max (0:ℝ) (((ed a∩ed b).card:ℝ)-1)=(∑ v∈ed a,if v∈ed b then 1 else 0)-1 := by
    have hPos : (1:ℝ)≤(ed a∩ed b).card := by exact_mod_cast Finset.card_pos.mpr (hMeet b hb)
    rw [max_eq_right (sub_nonneg.mpr hPos),← Finset.sum_filter]
    congr 1
    rw [show (ed a).filter (fun v => v∈ed b)=ed a∩ed b by ext v; simp,Finset.sum_const,nsmul_eq_mul,mul_one]
  calc
    _ = (∑ v∈ed a,rankLoad x (A.filter (fun e => v∈ed e)))-rankLoad x A := by
      trans ∑ b∈A,x b*((∑ v∈ed a,if v∈ed b then 1 else 0)-1)
      · exact Finset.sum_congr rfl (fun b hb => congrArg (fun t => x b*t) (hEq b hb))
      simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,Finset.mul_sum]
      unfold rankLoad
      rw [Finset.sum_comm (s := A)]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : v∈ed b <;> simp [h]
    _ ≤ _ := by
      apply sub_le_sub_right
      have hh := Finset.sum_le_sum (s := ed a) (fun v _ => hP v)
      simpa [hK] using hh

#print axioms private_clique_per_label_overlap_budget
end
end MatroidBounds
