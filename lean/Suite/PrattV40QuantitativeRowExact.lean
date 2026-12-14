import Suite.PrattResumeFKLResidueRow
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Exact normalized kernel row multiplicity for a genuine smooth
multiplier. The other coordinates are not merely bounded; they are
uniquely filled by the modular quotient. -/
theorem actual_smooth_predecessor_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) (m : ℕ)
    (hSupp : ∀ p : P, p ∈ Pratt.prattFKLRowSupport b ↔ p.val ∣ m) :
    (Pratt.prattFKLRowFiber P hP b m).card =
      ∏ p ∈ Pratt.prattFKLRowSupport b, (p.val-1) := by
  classical
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.property⟩
  let D := Pratt.prattFKLRowSupport b
  let A := Pratt.prattFKLRowFiber P hP b m
  let U := (p : D) → (ZMod p.val.val)ˣ
  have hneM (p : P) (h : p ∉ D) : (m : ZMod p.val) ≠ 0 := fun hz =>
    h ((hSupp p).2 ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  have hneB (p : P) (h : p ∉ D) : (b p : ZMod p.val)-1 ≠ 0 := by
    intro h0
    apply h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply Units.ext
    simpa only [Units.val_one] using sub_eq_zero.mp h0
  let liftState (u : U) (p : P) : (ZMod p.val)ˣ :=
    if h : p ∈ D then u ⟨p,h⟩ else
      Units.mk0 (((b p : ZMod p.val)-1)/(m : ZMod p.val)) (div_ne_zero (hneB p h) (hneM p h))
  have hs (u : U) : Pratt.prattFKLRowMatch P b (liftState u) m := by
    intro p
    by_cases h : p ∈ D
    · have hm := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr ((hSupp p).1 h)
      have hb : b p = 1 := (Finset.mem_filter.mp h).2
      rw [hm,hb,mul_zero,zero_add,Units.val_one]
    · simp only [liftState,dif_neg h,Units.val_mk0]
      rw [div_mul_cancel₀ _ (hneM p h),sub_add_cancel]
  let e : A ≃ U :=
    { toFun := fun a p => a.val p.val
      invFun := fun u => ⟨liftState u, (Pratt.pratt_fkl_row_fiber_mem P hP b _ m).2 (hs u)⟩
      left_inv := fun a => by
        apply Subtype.ext
        funext p
        by_cases h : p ∈ D
        · simp [liftState,h]
        · apply Units.ext
          apply mul_right_cancel₀ (hneM p h)
          have ha := (Pratt.pratt_fkl_row_fiber_mem P hP b _ m).1 a.property p
          have hLift := hs (fun j => a.val j.val) p
          exact add_right_cancel (hLift.trans ha.symm)
      right_inv := fun u => by
        funext p
        simp [liftState,p.property] }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_pi] at h
  simp only [ZMod.card_units] at h
  have h' : A.card = ∏ p : D, (p.val.val-1) := h
  exact h'.trans (Finset.prod_coe_sort D (fun p : P => p.val-1))

#print axioms actual_smooth_predecessor_card
end
end QuantitativePratt
