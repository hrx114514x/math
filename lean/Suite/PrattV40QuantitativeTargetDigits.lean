import Suite.PrattV40QuantitativeCanonicalPrefix

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def TargetDigitGrid (T : Finset ℕ) := ∀ p : T, Fin p.val

def extendTargetDigits (T : Finset ℕ) (v : TargetDigitGrid T) (p : ℕ) : ℕ :=
  if h : p ∈ T then (v ⟨p,h⟩).val else 0

theorem extendTargetDigits_injective (T : Finset ℕ) :
    Function.Injective (extendTargetDigits T) := by
  intro x y h
  funext p
  apply Fin.ext
  simpa [extendTargetDigits,p.property] using congrFun h p.val

def actualTargetDigits {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (T : Finset ℕ) (hT : T ⊆ P) (b : Pratt.PrattFKLState P) : TargetDigitGrid T := fun p =>
  ⟨normalizedFKLState b ⟨p.val,hT p.property⟩,
    (normalizedFKLState_bounds hP b ⟨p.val,hT p.property⟩).2⟩

theorem actualTargetVector_eq_extended_digits {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (T : Finset ℕ) (hT : T ⊆ P) (b : Pratt.PrattFKLState P) :
    actualTargetVector T hT b = extendTargetDigits T (actualTargetDigits hP T hT b) := by
  funext p
  by_cases hp : p ∈ T <;> simp [actualTargetVector,extendTargetDigits,actualTargetDigits,hp]

/-- The full private target vector grid has exactly the squarefree
product cardinality, and zero extension preserves every bad count. -/
theorem targetDigitGrid_card (T : Finset ℕ) : Nat.card (TargetDigitGrid T) = ∏ p ∈ T,p := by
  letI : Fintype (TargetDigitGrid T) := inferInstanceAs (Fintype (∀ p : T, Fin p.val))
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (∀ p : T, Fin p.val) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_coe_sort T (fun p : ℕ => p))

theorem extended_bad_card (T : Finset ℕ) (B : Finset (TargetDigitGrid T)) :
    (B.image (extendTargetDigits T)).card = B.card :=
  Finset.card_image_of_injOn (extendTargetDigits_injective T).injOn

theorem actualTargetVector_mem_extended_bad {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (T : Finset ℕ) (hT : T ⊆ P) (b : Pratt.PrattFKLState P) (B : Finset (TargetDigitGrid T)) :
    actualTargetVector T hT b ∈ B.image (extendTargetDigits T) ↔ actualTargetDigits hP T hT b ∈ B := by
  rw [actualTargetVector_eq_extended_digits hP]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    simpa [extendTargetDigits_injective T he] using hx
  · exact Finset.mem_image_of_mem _

#print axioms actualTargetVector_eq_extended_digits
#print axioms targetDigitGrid_card
#print axioms actualTargetVector_mem_extended_bad
end
end QuantitativePratt

