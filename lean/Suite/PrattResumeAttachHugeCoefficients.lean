import Suite.PrattResumeAttachFirstForms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
noncomputable section

/-- The actual word forms are in the sieve's coefficient window. This
    uses a stronger linear bound on each log-multiplier than needed by
    tiny multipliers; it avoids any appeal to coefficient genericity. -/
theorem pratt_attach_huge_coefficients (q : ℕ) (w : List ℕ) (v a b c : ℝ)
    (hv : 0≤v) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hq : 2≤q) (hqV : (q:ℝ)≤Real.exp (a*v^2))
    (hW : ∀ m∈w,2≤m ∧ (m:ℝ)≤Real.exp (b*v))
    (hLen : (w.length:ℝ)≤c*v) (hCut : a+b*c≤v)
    (i : ℕ) :
    ((prattAttachmentFirstForm q w i).1:ℝ)≤Real.exp (v^3) ∧
      ((prattAttachmentFirstForm q w i).2:ℝ)≤Real.exp (v^3) := by
  let u := w.take i
  have hu (m : ℕ) (hm : m∈u) := hW m (List.mem_of_mem_take hm)
  have hProd : ∀ z : List ℕ, (∀ m∈z,(m:ℝ)≤Real.exp (b*v)) →
      (z.prod:ℝ)≤(Real.exp (b*v))^z.length := by
    intro z
    induction z with
    | nil => simp
    | cons m z ih =>
      intro hz
      rw [List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ,mul_comm]
      exact mul_le_mul (ih (fun t ht=>hz t (List.mem_cons_of_mem _ ht)))
        (hz m (by simp)) (by positivity) (by positivity)
  have hP : ((primePathForm u).1:ℝ)≤Real.exp (b*v*((u.length:ℕ):ℝ)) := by
    rw [primePathForm_leading_product, mul_comm,Real.exp_nat_mul]
    exact hProd u (fun m hm=>(hu m hm).2)
  have hl : (u.length:ℝ)≤c*v := by
    have H : u.length≤w.length := by unfold u; rw [List.length_take]; exact Nat.min_le_right _ _
    exact (show (u.length:ℝ)≤w.length by exact_mod_cast H).trans hLen
  have hAL : ((prattAttachmentFirstForm q w i).1:ℝ) ≤ Real.exp (v^3) := by
    change ((q*(primePathForm u).1:ℕ):ℝ)≤_
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (a*v^2)*Real.exp (b*v*(u.length:ℝ)) :=
        mul_le_mul hqV hP (by positivity) (Real.exp_pos _).le
      _ = Real.exp (a*v^2+b*v*(u.length:ℝ)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have H₁ := mul_le_mul_of_nonneg_left hl (mul_nonneg hb hv)
        have H₂ := mul_le_mul_of_nonneg_right hCut (sq_nonneg v)
        nlinarith only [H₁,H₂]
  refine ⟨hAL,?_⟩
  have H := primePathForm_constant_lt_leading u (fun m hm=>(hu m hm).1)
  have H' : (prattAttachmentFirstForm q w i).2≤(prattAttachmentFirstForm q w i).1 := by
    change (primePathForm u).1+(primePathForm u).2≤q*(primePathForm u).1
    calc
      _ ≤ 2*(primePathForm u).1 := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  exact (show ((prattAttachmentFirstForm q w i).2:ℝ)≤(prattAttachmentFirstForm q w i).1 by exact_mod_cast H').trans hAL

#print axioms pratt_attach_huge_coefficients
end
end Pratt
