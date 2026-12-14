import Suite.PrattResumeFKLResidueRow
import Suite.PrattResumeFKLWalkWords
import Suite.PrattResumeActualRouteWords

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def prattFKLStateOfNat {P : Finset ℕ} [∀ p : ↥P,Fact p.val.Prime] (q : ℕ) :
    PrattFKLState P :=
  fun p=>if h : (q:ZMod p.val)=0 then 1 else Units.mk0 _ h

theorem pratt_fkl_state_digit {P : Finset ℕ} [∀ p : ↥P,Fact p.val.Prime] (q : ℕ)
    (p : ↥P) (hq : ¬p.val∣q) :
    (prattFKLStateOfNat (P:=P) q p : ZMod p.val) = (q:ZMod p.val) := by
  unfold prattFKLStateOfNat
  rw [dif_neg (fun h=>hq ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h))]
  rfl

theorem pratt_fkl_actual_affine_digit_step {P : Finset ℕ} [∀ p : ↥P,Fact p.val.Prime]
    (q m : ℕ) (hq : ∀ p∈P,¬p∣q) (hr : ∀ p∈P,¬p∣m*q+1) :
    prattFKLRowMatch P (prattFKLStateOfNat (m*q+1)) (prattFKLStateOfNat q) m := by
  intro p
  rw [pratt_fkl_state_digit _ _ (hq _ p.prop),pratt_fkl_state_digit _ _ (hr _ p.prop),
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm]

/-- Actual prime-chain words with no small prime divisors are admitted
    by the reverse word system at their exact endpoint residue digits. -/
theorem pratt_fkl_actual_word_membership (P S : Finset ℕ) [∀ p : ↥P,Fact p.val.Prime]
    (q : ℕ) (w : List ℕ) (hS : ∀ m∈w,m∈S)
    (hPrime : ∀ i ≤ w.length,∀ p∈P,¬p∣readPrimePath q (w.take i)) :
    by
      classical
      exact w.reverse∈prattFKLWalkWords S (prattFKLRowMatch P) w.length
        (prattFKLStateOfNat (readPrimePath q w)) (prattFKLStateOfNat q) := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp [prattFKLWalkWords,readPrimePath]
  | append_singleton u m ih =>
    let r := readPrimePath q u
    have hw (i : ℕ) (hi : i ≤ u.length) : ∀ p∈P,¬p∣readPrimePath q (u.take i) := by
      have H := hPrime i (by simp only [List.length_append,List.length_singleton]; omega)
      rwa [List.take_append_of_le_length hi] at H
    have HA := ih (fun t ht=>hS _ (List.mem_append_left _ ht)) hw
    have hR : ∀ p∈P,¬p∣r := by
      have H := hw u.length le_rfl
      rwa [List.take_length] at H
    have hR' : ∀ p∈P,¬p∣m*r+1 := by
      have H := hPrime (u++[m]).length le_rfl
      rw [List.take_length,readPrimePath_append] at H
      exact H
    have Hstep := pratt_fkl_actual_affine_digit_step (P:=P) r m hR hR'
    rw [readPrimePath_append,List.length_append,List.length_singleton,List.reverse_append]
    change m::u.reverse∈prattFKLWalkWords S (prattFKLRowMatch P) (u.length+1)
      (prattFKLStateOfNat (m*r+1)) (prattFKLStateOfNat q)
    simp only [prattFKLWalkWords,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨prattFKLStateOfNat r,
      ⟨m,Finset.mem_filter.mpr ⟨hS m (by simp),Hstep⟩,Finset.mem_image.mpr ⟨u.reverse,HA,rfl⟩⟩⟩

#print axioms pratt_fkl_actual_word_membership
end
end Pratt
