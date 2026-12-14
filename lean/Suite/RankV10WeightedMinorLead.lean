import Suite.RankV10MinorVanishingIdealPower
import Mathlib.LinearAlgebra.Matrix.Block

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 1700000

private theorem prod_mem_pow_weight {R J : Type*} [CommRing R]
    (I : Ideal R) (s : Finset J) (w : J → ℕ) (a : J → R) (ha : ∀ j ∈ s, a j ∈ I^(w j)) :
    (∏ j ∈ s, a j) ∈ I^(∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (ha _ (Finset.mem_insert_self _ _))
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private theorem prod_sub_mem_next_pow_weight {R J : Type*} [CommRing R]
    (I : Ideal R) (s : Finset J) (w : J → ℕ) (a b : J → R)
    (ha : ∀ j ∈ s, a j ∈ I^(w j)) (hb : ∀ j ∈ s, b j ∈ I^(w j))
    (h : ∀ j ∈ s, a j - b j ∈ I^(w j+1)) :
    (∏ j ∈ s, a j) - ∏ j ∈ s, b j ∈ I^((∑ j ∈ s, w j)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have ha' : ∀ j ∈ s, a j ∈ I^(w j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, b j ∈ I^(w j) := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have h₁ := Ideal.mul_mem_mul (h i (Finset.mem_insert_self _ _))
       (prod_mem_pow_weight I s w a ha')
    have h₂ := Ideal.mul_mem_mul (hb i (Finset.mem_insert_self _ _))
       (ih ha' hb' fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [← pow_add,show w i + 1 + (∑ j ∈ s, w j) = w i + (∑ j ∈ s, w j) + 1 by omega] at h₁
    rw [← pow_add,← Nat.add_assoc] at h₂
    convert (I^(w i + (∑ j ∈ s, w j) + 1)).add_mem h₁ h₂ using 1 <;> ring

/-- The determinant leading class is multilinear with the actual
orders of the individual columns. The pivot columns may have order
zero; kernel columns have order one. -/
theorem determinant_congr_mod_weighted_next_power {R J : Type*} [CommRing R]
    [Fintype J] [DecidableEq J] (I : Ideal R) (w : J → ℕ)
    (A B : Matrix J J R)
    (ha : ∀ i j, A i j ∈ I^(w j)) (hb : ∀ i j, B i j ∈ I^(w j))
    (h : ∀ i j, A i j - B i j ∈ I^(w j+1)) :
    A.det - B.det ∈ I^((∑ j, w j)+1) := by
  classical
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro e _
  rw [← smul_sub,Units.smul_def,zsmul_eq_mul]
  apply Ideal.mul_mem_left
  exact prod_sub_mem_next_pow_weight I Finset.univ w
    (fun j => A (e j) j) (fun j => B (e j) j)
    (fun j _ => ha _ j) (fun j _ => hb _ j) (fun j _ => h _ j)

#print axioms determinant_congr_mod_weighted_next_power
end PPTRank
