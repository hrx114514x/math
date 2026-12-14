import Suite.PPTV15Replacement
import Mathlib.Algebra.BigOperators.Fin

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {A : Type}

def telescopingSlotWord {k : ℕ} (x : A→ℂ) (h : Fin k→A→ℂ)
    (r : Fin k) (u : A→ℂ) (j : Fin k) : A→ℂ :=
  if j<r then h j else if j=r then u else x

theorem telescopingSlotWord_castSucc {k : ℕ} (x : A→ℂ) (h : Fin (k+1)→A→ℂ)
    (r j : Fin k) (u : A→ℂ) :
    telescopingSlotWord x h r.castSucc u j.castSucc =
      telescopingSlotWord x (fun i => h i.castSucc) r u j := by
  simp [telescopingSlotWord,Fin.castSucc_lt_castSucc_iff]

theorem telescopingSlotWord_before_last {k : ℕ} (x : A→ℂ) (h : Fin (k+1)→A→ℂ)
    (r : Fin k) (u : A→ℂ) : telescopingSlotWord x h r.castSucc u (Fin.last k)=x := by
  have lt := Fin.castSucc_lt_last r
  simp [telescopingSlotWord,not_lt_of_ge lt.le,ne_of_gt lt]

theorem telescopingSlotWord_at_last {k : ℕ} (x : A→ℂ) (h : Fin (k+1)→A→ℂ)
    (j : Fin k) (u : A→ℂ) :
    telescopingSlotWord x h (Fin.last k) u j.castSucc=h j.castSucc := by
  simp [telescopingSlotWord,Fin.castSucc_lt_last]

theorem tensor_slot_linearity {k s : ℕ} (x : A→ℂ) (h : Fin k→A→ℂ)
    (r : Fin k) (u : Fin s→A→ℂ) :
    tensorProductVec (telescopingSlotWord x h r (∑ j,u j)) =
      ∑ j,tensorProductVec (telescopingSlotWord x h r (u j)) := by
  funext a
  have e (w : A→ℂ) : tensorProductVec (telescopingSlotWord x h r w) a =
      (∏ j∈(Finset.univ : Finset (Fin k)).erase r,
        telescopingSlotWord x h r (0:A→ℂ) j (a j))*w (a r) := by
    unfold tensorProductVec
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
    have e : (∏ j∈(Finset.univ : Finset (Fin k)).erase r, telescopingSlotWord x h r w j (a j)) =
        ∏ j∈(Finset.univ : Finset (Fin k)).erase r, telescopingSlotWord x h r (0:A→ℂ) j (a j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have ne := (Finset.mem_erase.mp hj).1
      simp [telescopingSlotWord,ne]
    rw [e]
    simp only [telescopingSlotWord,lt_irrefl,if_false,if_true]
  simp only [Finset.sum_apply,e,Finset.mul_sum]

theorem finite_group_tensor_telescope {k : ℕ} (x : A→ℂ) (h : Fin k→A→ℂ) :
    tensorProductVec (fun _ : Fin k => x)-tensorProductVec h =
       ∑ r : Fin k,tensorProductVec (telescopingSlotWord x h r (x-h r)) := by
  induction k with
  | zero =>
    funext a
    simp [tensorProductVec]
  | succ k ih =>
    funext a
    let b (j : Fin k) := a j.castSucc
    have prev := congrFun (ih (fun i => h i.castSucc)) b
    simp only [tensorProductVec,Pi.sub_apply,Finset.sum_apply] at prev ⊢
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
    have e (r : Fin k) :
        (∏ j : Fin (k+1), telescopingSlotWord x h r.castSucc (x-h r.castSucc) j (a j)) =
          (∏ j : Fin k, telescopingSlotWord x (fun i => h i.castSucc) r
            (x-h r.castSucc) j (b j))*x (a (Fin.last k)) := by
      rw [Fin.prod_univ_castSucc,telescopingSlotWord_before_last]
      congr 1
      exact Finset.prod_congr rfl (fun j _ => by rw [telescopingSlotWord_castSucc])
    simp_rw [e,←Finset.sum_mul]
    rw [←prev,Fin.prod_univ_castSucc]
    simp only [telescopingSlotWord_at_last]
    rw [show telescopingSlotWord x h (Fin.last k) (x-h (Fin.last k)) (Fin.last k)=x-h (Fin.last k) by
      simp [telescopingSlotWord]]
    simp only [Pi.sub_apply,b]
    ring

theorem finite_group_actual_occurrence_telescope {k s : ℕ} (x : A→ℂ) (u : Fin k→Fin s→A→ℂ)
    (h : Fin k→A→ℂ) (defect : ∀ r,h r=x-∑ j,u r j) :
    tensorProductVec (fun _ : Fin k => x)-tensorProductVec h =
      ∑ r : Fin k,∑ j : Fin s,tensorProductVec (telescopingSlotWord x h r (u r j)) := by
  rw [finite_group_tensor_telescope]
  apply Finset.sum_congr rfl
  intro r _
  rw [←tensor_slot_linearity,show x-h r=∑ j,u r j by rw [defect,sub_sub_cancel]]

#print axioms finite_group_actual_occurrence_telescope
end
end LeanSuite.PPTSlot
