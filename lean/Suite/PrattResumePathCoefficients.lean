import Suite.PrattResumeAffinePath
import Suite.PrattV14LargeLinksLogTail

namespace Pratt
open scoped BigOperators
noncomputable section

theorem primePathForm_leading_product (word : List ℕ) :
    (primePathForm word).1=word.prod := by
  induction word with
  | nil => rfl
  | cons m w ih =>
      simp only [primePathForm, List.prod_cons,ih,Nat.mul_comm]

theorem primePathForm_constant_lt_leading (word : List ℕ)
    (h : ∀ m ∈ word, 2 ≤ m) :
    (primePathForm word).2 < (primePathForm word).1 := by
  induction word with
  | nil => decide
  | cons m w ih =>
      have h₁ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hm := h m (List.mem_cons_self ..)
      simp only [primePathForm]
      calc
        _ < (primePathForm w).1+(primePathForm w).1 := Nat.add_lt_add_left h₁ _
        _ = (primePathForm w).1*2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm

/-- Literal coefficient support for the forms in the path sieve:
    the constant coefficient never exceeds the leading coefficient,
    which is exactly the product of all preceding multipliers. -/
theorem primePathForm_supported (word : List ℕ) (D : ℕ)
    (h : ∀ m ∈ word, 2 ≤ m) (hprod : word.prod ≤ D) :
    (primePathForm word).1≤D ∧ (primePathForm word).2<D := by
  have hA := primePathForm_leading_product word
  exact ⟨hA.symm ▸ hprod,
    (primePathForm_constant_lt_leading word h).trans_le (hA.symm ▸ hprod)⟩

/-- Every actual multiplier word dominates the weight of its path,
    even with the optional logarithmic tilt dropped. -/
theorem primePath_harmonic_weight (word : List ℕ) (q : ℕ) (hq : 0<q)
    (h : ∀ m ∈ word, 2 ≤ m) (t : ℝ) (ht : 0≤t) :
    t^word.length*(q:ℝ)/(readPrimePath q word:ℝ) ≤
      (word.map (fun (m : ℕ) => t/(m:ℝ))).prod := by
  have hProduct (w : List ℕ) :
      (w.map (fun (m : ℕ) => t/(m:ℝ))).prod = t^w.length/(w.prod:ℝ) := by
    induction w with
    | nil => simp
    | cons m w ih =>
        simp only [List.map_cons,List.prod_cons,List.length_cons, ih, pow_succ,Nat.cast_mul]
        rw [div_mul_div_comm,mul_comm t]
  rw [hProduct]
  have hProd : 0<word.prod := by
    rw [←primePathForm_leading_product]
    exact primePathForm_positive word (fun m hm => (by decide : 0<2).trans_le (h m hm))
  have hProd' : (0:ℝ)<word.prod := by exact_mod_cast hProd
  have hQ' : (0:ℝ)<q := by exact_mod_cast hq
  have hV : (word.prod:ℝ)*(q:ℝ) ≤ (readPrimePath q word:ℝ) := by
    rw [primePathForm_read,primePathForm_leading_product,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hR : (0:ℝ)<readPrimePath q word := (mul_pos hProd' hQ').trans_le hV
  apply (div_le_div_iff₀ hR hProd').mpr
  simpa only [mul_assoc,mul_comm (q:ℝ) (word.prod:ℝ)] using
    mul_le_mul_of_nonneg_left hV (pow_nonneg ht _)

#print axioms primePathForm_supported
#print axioms primePath_harmonic_weight
end
end Pratt
