import Suite.FranklV10ShiftCrossEntropy
import Suite.FranklV22ThreeCopyTensorKL

namespace FranklV22ThreeCopyEntropyGrouping
open Finset Real FranklV10Coupling
noncomputable section
variable {I : Type*} [Fintype I]

/-- Entropy cannot increase when the entries are replaced by their sum. -/
theorem fiber_entropy (p : I→ℝ) (hp : ∀ i,0≤p i) :
    entropyTerm (∑ i,p i)≤∑ i,entropyTerm (p i) := by
  have h (i : I) : -(p i*log (∑ j,p j))≤entropyTerm (p i) := by
    rcases eq_or_lt_of_le (hp i) with he|he
    · simp [←he,entropyTerm]
    have hh : p i≤∑ j,p j := single_le_sum (fun j _ => hp j) (mem_univ i)
    unfold entropyTerm
    exact neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log he hh) he.le)
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  simpa only [sum_neg_distrib,←sum_mul,entropyTerm] using hh

theorem joint_entropy_at_least_first {A B : Type*} [Fintype A] [Fintype B]
    (p : A×B→ℝ) (hp : ∀ z,0≤p z) :
    (∑ a,entropyTerm (∑ b,p (a,b)))≤∑ z,entropyTerm (p z) := by
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun a _ => fiber_entropy (fun b => p (a,b)) (fun b => hp (a,b)))

/-- Summing the first and second conditional terms by the two halves of
an observable binary partition, with exact total masses. -/
theorem partition_cost (p : I→ℝ) (bad : I→Prop) [DecidablePred bad] (c d : ℝ) :
    (∑ i,p i*(if bad i then c else d)) =
      c*(∑ i,if bad i then p i else 0)+d*(∑ i,if bad i then 0 else p i) := by
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem partition_mass (p : I→ℝ) (bad : I→Prop) [DecidablePred bad] :
    (∑ i,if bad i then p i else 0)+(∑ i,if bad i then 0 else p i)=∑ i,p i := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

end
end FranklV22ThreeCopyEntropyGrouping
#print axioms FranklV22ThreeCopyEntropyGrouping.joint_entropy_at_least_first
