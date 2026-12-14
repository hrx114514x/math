import Suite.PrattResumeFKLResidueRow
import Suite.PrattV40QuantitativeTraceMass

namespace QuantitativePratt
noncomputable section

def normalizedFKLState {P : Finset ℕ} (b : Pratt.PrattFKLState P) (p : P) : ℕ :=
  (b p : ZMod p.val).val

theorem normalizedFKLState_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) (p : P) :
    0 < normalizedFKLState b p ∧ normalizedFKLState b p < p.val := by
  letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
  exact ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (Units.ne_zero _)), ZMod.val_lt _⟩

/-- The actual product-unit states used for normalized rows and the
natural digit states used by the affine-offset proof agree bijectively. -/
def normalizedFKLStateEquiv (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pratt.PrattFKLState P ≃ {a : P → ℕ // ∀ p : P, 0 < a p ∧ a p < p.val} where
  toFun b := ⟨normalizedFKLState b, normalizedFKLState_bounds hP b⟩
  invFun n p :=
    letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
    Units.mk0 (n.val p : ZMod p.val) (by
      intro h
      have hh := congrArg ZMod.val h
      have H := ZMod.val_natCast_of_lt (n.property p).2
      rw [H,ZMod.val_zero] at hh
      exact (n.property p).1.ne' hh)
  left_inv b := by
    funext p
    letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
    apply Units.ext
    exact ZMod.natCast_zmod_val _
  right_inv n := by
    apply Subtype.ext
    funext p
    letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
    exact ZMod.val_natCast_of_lt (n.property p).2

theorem actual_FKL_step_iff_nat_affine {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b a : Pratt.PrattFKLState P) (m : ℕ) :
    Pratt.prattFKLRowMatch P b a m ↔ ∀ p : P,
      normalizedFKLState b p ≡ 1 + m*normalizedFKLState a p [MOD p.val] := by
  constructor
  · intro h p
    letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
    apply (ZMod.eq_iff_modEq_nat p.val).mp
    simp only [normalizedFKLState, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val]
    simpa only [add_comm,mul_comm] using (h p).symm
  · intro h p
    letI : Fact p.val.Prime := ⟨hP p.val p.property⟩
    have z := (ZMod.eq_iff_modEq_nat p.val).mpr (h p)
    simp only [normalizedFKLState, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] at z
    simpa only [add_comm,mul_comm] using z.symm

/-- Actual histories in the finite smooth backwards kernel. -/
inductive ActualFKLTrace (P : Finset ℕ) :
    List ℕ → Pratt.PrattFKLState P → List (Pratt.PrattFKLState P) → Prop
  | nil (z : Pratt.PrattFKLState P) : ActualFKLTrace P [] z [z]
  | cons {w z tail} (m : ℕ) (a b : Pratt.PrattFKLState P)
      (step : Pratt.prattFKLRowMatch P a b m) (next : ActualFKLTrace P w z (b::tail)) :
      ActualFKLTrace P (m::w) z (a::b::tail)

theorem actualFKLTrace_normalized {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {w : List ℕ} {z : Pratt.PrattFKLState P} {t : List (Pratt.PrattFKLState P)}
    (ht : ActualFKLTrace P w z t) :
    NormalizedTrace P w (normalizedFKLState z) (t.map normalizedFKLState) := by
  induction ht with
  | nil => exact NormalizedTrace.nil _
  | @cons w z tail m a b step next ih =>
    exact NormalizedTrace.cons m (normalizedFKLState a) (normalizedFKLState b)
      (fun p => (normalizedFKLState_bounds hP a p).2)
      ((actual_FKL_step_iff_nat_affine hP a b m).mp step) ih

#print axioms normalizedFKLStateEquiv
#print axioms actual_FKL_step_iff_nat_affine
#print axioms actualFKLTrace_normalized
end
end QuantitativePratt
