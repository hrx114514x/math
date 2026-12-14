import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace QuantitativePratt

/-- Count the source's low-prime products via their genuine prime exponents. -/
theorem count_capped_exponent_products (P F : Finset ℕ) (B : ℕ)
    (h0 : ∀ m ∈ F, m ≠ 0)
    (hs : ∀ m ∈ F, ∀ p, p ∉ P → m.factorization p = 0)
    (hB : ∀ m ∈ F, ∀ p ∈ P, m.factorization p ≤ B) :
    F.card ≤ (B+1)^P.card := by
  classical
  let f (m : F) (p : P) : Fin (B+1) :=
    ⟨(m.val).factorization p.val, Nat.lt_succ_of_le (hB m.val m.property p.val p.property)⟩
  have hinj : Function.Injective f := by
    intro m n hmn
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (h0 m.val m.property) (h0 n.val n.property)
    intro p
    by_cases h : p ∈ P
    · exact congrArg Fin.val (congrFun hmn ⟨p,h⟩)
    · rw [hs m.val m.property p h, hs n.val n.property p h]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

/-- Separating the low-prime part from the cost-capped high-prime part
gives a product profile bound without assuming either part is random. -/
theorem count_split_product_profiles (F L : Finset ℕ) (H : ℕ) (l h : ℕ → ℕ)
    (hF : ∀ m ∈ F, l m ∈ L ∧ h m < H ∧ m = l m * h m) :
    F.card ≤ L.card * H := by
  classical
  let f := fun m => (l m, h m)
  have hi : Set.InjOn f (↑F : Set ℕ) := by
    intro m hm n hn hh
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change l m = l n at h₁
    change h m = h n at h₂
    rw [(hF m hm).2.2, (hF n hn).2.2, h₁, h₂]
  have hsub : F.image f ⊆ L.product (Finset.range H) := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨(hF m hm).1, Finset.mem_range.mpr (hF m hm).2.1⟩
  have hh := Finset.card_le_card hsub
  simpa [Finset.card_image_of_injOn hi] using hh

#print axioms count_capped_exponent_products
#print axioms count_split_product_profiles
end QuantitativePratt
