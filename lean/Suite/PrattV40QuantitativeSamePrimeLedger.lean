import Mathlib.Tactic

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- Exactly the same-prime off-diagonal payroll: each chosen prime has
at most J² ordered clock pairs, not an additional prime multiplicity. -/
theorem source_same_prime_ledger {P : Type*} (R : Finset P) (W : Finset ℕ)
    (d : (P×ℕ) → (P×ℕ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ p ∈ R, ∀ j ∈ W, ∀ l ∈ W,j ≠ l → d (p,j) (p,l) ≤ C) :
    let F := R.product W
    (∑ i ∈ F,∑ j ∈ F,if i.1 = j.1 ∧ i.2 ≠ j.2 then d i j else 0) ≤
      (R.card:ℝ)*(W.card:ℝ)^2*C := by
  intro F
  have hInner (p : P) (hp : p ∈ R) (j : ℕ) (hj : j ∈ W) :
      (∑ l ∈ F,if p = l.1 ∧ j ≠ l.2 then d (p,j) l else 0) ≤ (W.card:ℝ)*C := by
    let D := W.filter (fun l => j ≠ l)
    have hEq : (F.filter (fun l => p = l.1 ∧ j ≠ l.2)) = D.image (fun l => (p,l)) := by
      ext e
      rcases e with ⟨q,l⟩
      constructor
      · intro he
        obtain ⟨hf,hEq,hn⟩ := Finset.mem_filter.mp he
        obtain ⟨hq,hl⟩ := Finset.mem_product.mp hf
        have heq : p = q := hEq
        subst q
        exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hn⟩,rfl⟩
      · intro he
        obtain ⟨t,ht,he⟩ := Finset.mem_image.mp he
        obtain ⟨ht',hn⟩ := Finset.mem_filter.mp ht
        rw [← he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,ht'⟩,rfl,hn⟩
    rw [← Finset.sum_filter,hEq,Finset.sum_image]
    · have H := Finset.sum_le_sum (fun l hl => h p hp j hj l
        (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2)
      refine H.trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hC
    · intro a ha b hb he
      exact congrArg Prod.snd he
  calc
    _ ≤ ∑ _ ∈ F,(W.card:ℝ)*C := Finset.sum_le_sum (fun i hi => by
      obtain ⟨hp,hj⟩ := Finset.mem_product.mp hi
      exact hInner i.1 hp i.2 hj)
    _ = _ := by
      have he : F.card = R.card * W.card := Finset.card_product R W
      rw [Finset.sum_const,nsmul_eq_mul,he,Nat.cast_mul]
      ring

#print axioms source_same_prime_ledger
end
end QuantitativePratt
