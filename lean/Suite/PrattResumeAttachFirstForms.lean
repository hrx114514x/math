import Suite.PrattResumePathCoefficients
import Suite.PrattResumeManuscriptForms

namespace Pratt
open scoped BigOperators
noncomputable section

def prattAttachmentFirstForm (q : ℕ) (word : List ℕ) (i : ℕ) : ℕ×ℕ :=
  let p := primePathForm (word.take i)
  (q*p.1,p.1+p.2)

/-- For large first multipliers, these are affine forms in that
    multiplier rather than in the starting prime. -/
theorem pratt_attachment_first_form_read (q m : ℕ) (w : List ℕ) (i : ℕ) :
    (prattAttachmentFirstForm q w i).1*m+(prattAttachmentFirstForm q w i).2 =
      readPrimePath (m*q+1) (w.take i) := by
  rw [primePathForm_read]
  unfold prattAttachmentFirstForm
  dsimp only
  ring

theorem pratt_attachment_first_forms_det_positive (q : ℕ) (hq : 0<q)
    (w : List ℕ) (hw : ∀ m∈w,0<m) (i j : ℕ) (hij : i<j) (hj : j ≤ w.length) :
    (prattAttachmentFirstForm q w j).1*(prattAttachmentFirstForm q w i).2 <
      (prattAttachmentFirstForm q w i).1*(prattAttachmentFirstForm q w j).2 := by
  let u := w.take i
  let v := (w.take j).drop i
  have huv : u++v=w.take j := by
    unfold u v
    have E : (w.take j).take i = w.take i := by rw [List.take_take,Nat.min_eq_left hij.le]
    rw [←E,List.take_append_drop]
  have hU : ∀ m∈u,0<m := fun m hm=> hw _ (List.mem_of_mem_take hm)
  have hV : ∀ m∈v,0<m := fun m hm=> hw _ (List.mem_of_mem_take (List.mem_of_mem_drop hm))
  have hVn : v≠[] := by
    intro E
    have H := congrArg List.length E
    simp only [v,List.length_drop,List.length_take,Nat.min_eq_left hj,List.length_nil] at H
    omega
  have H := primePathForm_prefix_cross_lt u v hU hV hVn
  rw [huv] at H
  unfold prattAttachmentFirstForm
  dsimp only
  have H' := Nat.mul_lt_mul_of_pos_left H hq
  have E₁ : q*(primePathForm (w.take j)).1*((primePathForm u).1+(primePathForm u).2) =
      q*((primePathForm (w.take j)).1*(primePathForm u).1)+q*((primePathForm (w.take j)).1*(primePathForm u).2) := by ring
  have E₂ : q*(primePathForm u).1*((primePathForm (w.take j)).1+(primePathForm (w.take j)).2) =
      q*((primePathForm (w.take j)).1*(primePathForm u).1)+q*((primePathForm u).1*(primePathForm (w.take j)).2) := by ring
  change _ < _ at H'
  rw [E₁,E₂]
  exact Nat.add_lt_add_left H' _

#print axioms pratt_attachment_first_form_read
#print axioms pratt_attachment_first_forms_det_positive
end
end Pratt
