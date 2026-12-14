import Suite.PrattResumeAffineIncidence

namespace Pratt
open scoped BigOperators
noncomputable section

/-- An estimate B/P for every actual starting class gives B globally,
    even when each class uses a different collection of descriptions. -/
theorem pratt_sum_starting_residues (P : ℕ) (hP : 0<P) (E : Finset ℕ)
    (f : ℕ→ZMod P) (B : ℝ)
    (h : ∀ r : ZMod P, ((E.filter fun x=>f x=r).card:ℝ)≤B/P) :
    (E.card:ℝ)≤B := by
  classical
  letI : NeZero P := ⟨hP.ne'⟩
  have Hp : 0<(P:ℝ) := by exact_mod_cast hP
  have H : ∑ r : ZMod P, ((E.filter fun x=>f x=r).card:ℝ)=(E.card:ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Finset.sum_comm]
    rw [← show (∑ _x∈E,(1:ℝ))=(E.card:ℝ) by simp]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_ite_eq Finset.univ (f x) (fun _=> (1:ℝ))]
    simp
  calc
    _ = ∑ r : ZMod P, ((E.filter fun x=>f x=r).card:ℝ) := H.symm
    _ ≤ ∑ _r : ZMod P, B/P := Finset.sum_le_sum (fun r _=>h r)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ,ZMod.card,nsmul_eq_mul]; field_simp

#print axioms pratt_sum_starting_residues
end
end Pratt
