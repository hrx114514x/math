import Suite.PPTV22SingleChannel

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

theorem positive_iter_EB_persists (G : M→ₗ[ℂ]M) (p : (J G).PosSemidef)
    (n k : ℕ) (h : productSeparable (J (iterPositive G n))) :
    productSeparable (J (iterPositive G (n+k))) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change productSeparable (J (G.comp (iterPositive G (n+k))))
    rw [entryContract_from_Choi]
    exact productSeparable_entryContract_right _ _ ih p

theorem eb_power_exact_threshold (G : M→ₗ[ℂ]M) (p : (J G).PosSemidef) (n : ℕ)
    (no : ¬productSeparable (J (iterPositive G n))) (yes : productSeparable (J (iterPositive G (n+1)))) :
    ∀ j, productSeparable (J (iterPositive G j)) ↔ n<j := by
  intro j
  constructor
  · intro hs
    by_contra! h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact no (positive_iter_EB_persists G p j k hs)
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤j by omega)
    exact positive_iter_EB_persists G p (n+1) k yes

#print axioms eb_power_exact_threshold
end
end LeanSuite.PPTSlot
