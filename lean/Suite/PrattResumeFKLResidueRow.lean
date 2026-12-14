import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1300000

abbrev PrattFKLState (P : Finset ℕ) := (p : ↥P) → (ZMod p.val)ˣ

private def fklPrimeFact (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (p : ↥P) :
    Fact p.val.Prime := ⟨hP p.val p.prop⟩

def prattFKLRowMatch (P : Finset ℕ) (b a : PrattFKLState P) (m : ℕ) : Prop :=
  ∀ p : ↥P, (a p : ZMod p.val)*(m:ZMod p.val)+1=(b p:ZMod p.val)

def prattFKLRowSupport {P : Finset ℕ} (b : PrattFKLState P) : Finset (↥P) := by
  classical
  exact Finset.univ.filter (fun p=>b p=1)

theorem pratt_fkl_row_support_iff (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b a : PrattFKLState P) (m : ℕ) (H : prattFKLRowMatch P b a m) (p : ↥P) :
    p∈prattFKLRowSupport b ↔ p.val∣m := by
  classical
  letI := fklPrimeFact P hP p
  simp only [prattFKLRowSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro Hb
    have H' := H p
    rw [Hb,Units.val_one] at H'
    have HH : (a p:ZMod p.val)*(m:ZMod p.val)=0 := by
      exact add_right_cancel (by simpa only [zero_add] using H')
    exact (mul_eq_zero.mp HH).resolve_left (Units.ne_zero _)
  · intro Hm
    apply Units.ext
    have H' := H p
    rw [Hm,mul_zero,zero_add] at H'
    exact H'.symm

def prattFKLRowFiber (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b : PrattFKLState P) (m : ℕ) : Finset (PrattFKLState P) := by
  classical
  letI : ∀ p : ↥P,Fact p.val.Prime := fklPrimeFact P hP
  exact Finset.univ.filter (fun a=>prattFKLRowMatch P b a m)

theorem pratt_fkl_row_fiber_mem (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b a : PrattFKLState P) (m : ℕ) :
    a∈prattFKLRowFiber P hP b m ↔ prattFKLRowMatch P b a m := by
  simp [prattFKLRowFiber]

/-- In a fixed predecessor row, for each multiplier m all coordinates
    outside its mandatory prime support are uniquely determined. The
    remaining free coordinates cost exactly p−1 choices per p. Working
    in product residue digits avoids any extraneous CRT surjectivity
    premise. -/
theorem pratt_fkl_predecessor_degree (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b : PrattFKLState P) (m : ℕ) :
    (prattFKLRowFiber P hP b m).card ≤
      ∏ p∈prattFKLRowSupport b,(p.val-1) := by
  classical
  letI : ∀ p : ↥P,Fact p.val.Prime := fklPrimeFact P hP
  let A := prattFKLRowFiber P hP b m
  let D := prattFKLRowSupport b
  change A.card≤∏ p∈D,(p.val-1)
  let f (a : {a : PrattFKLState P // a∈A}) (p : ↥D) := a.val p.val
  have hInj : Function.Injective f := by
    intro a a' E
    apply Subtype.ext
    funext p
    by_cases hp : p∈D
    · exact congrFun E ⟨p,hp⟩
    · have hM : (m:ZMod p.val)≠0 := by
        intro H
        have H' := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp H
        exact hp ((pratt_fkl_row_support_iff P hP b a.val m ((pratt_fkl_row_fiber_mem P hP b a.val m).mp a.prop) p).mpr H')
      apply Units.ext
      apply mul_right_cancel₀ hM
      have H := ((pratt_fkl_row_fiber_mem P hP b a.val m).mp a.prop) p
      have H' := ((pratt_fkl_row_fiber_mem P hP b a'.val m).mp a'.prop) p
      exact add_right_cancel (H.trans H'.symm)
  have H := Fintype.card_le_of_injective f hInj
  rw [Fintype.card_coe,Fintype.card_pi] at H
  simp only [ZMod.card_units] at H
  have H' : A.card≤∏ p : ↥D,((p.val.val:ℕ)-1) := H
  exact H'.trans_eq (Finset.prod_coe_sort D (fun p : ↥P => (p.val:ℕ)-1))

theorem pratt_fkl_two_in_support (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (h₂ : 2∈P) (b : PrattFKLState P) :
    (⟨2,h₂⟩ : ↥P)∈prattFKLRowSupport b := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let p : ↥P := ⟨2,h₂⟩
  have E : Subsingleton (ZMod 2)ˣ := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [ZMod.card_units]
  unfold prattFKLRowSupport
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, Subsingleton.elim (b p) 1⟩

#print axioms pratt_fkl_predecessor_degree
#print axioms pratt_fkl_two_in_support
end
end Pratt
