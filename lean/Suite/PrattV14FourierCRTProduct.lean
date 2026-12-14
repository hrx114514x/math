import Suite.PrattV14CRTNegInverse
import Suite.PrattV14FourierCoset

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem stdChar_modulus_product {r c : ℕ} [NeZero r] [NeZero c]
    (z : ZMod (r*c)) :
    ZMod.stdAddChar (N:=r) (ZMod.castHom (dvd_mul_right r c) (ZMod r) z) =
      ZMod.stdAddChar (N:=r*c) ((c:ZMod (r*c))*z) := by
  have H : ZMod.castHom (dvd_mul_right r c) (ZMod r) z = (z.val:ZMod r) := by
    calc
      _ = ZMod.castHom (dvd_mul_right r c) (ZMod r) (z.val:ZMod (r*c)) :=
        congrArg (ZMod.castHom (dvd_mul_right r c) (ZMod r)) z.natCast_zmod_val.symm
      _ = _ := map_natCast _ _
  rw [H,← scaled_stdChar r c z.val,Nat.cast_mul,ZMod.natCast_zmod_val]

theorem stdChar_modulus_divisor {D r : ℕ} [NeZero D] [NeZero r] (h : r∣D) (z : ZMod D) :
    ZMod.stdAddChar (N:=r) (ZMod.castHom h (ZMod r) z) =
      ZMod.stdAddChar (N:=D) ((((D/r:ℕ)):ZMod D)*z) := by
  obtain ⟨c,hc⟩ := h
  subst D
  letI : NeZero c := ⟨fun H => NeZero.ne (r*c) (by simp [H])⟩
  rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero (NeZero.ne r))]
  exact stdChar_modulus_product z

theorem addChar_finset_sum_product {A M I : Type*} [CommMonoid M]
    [AddCommMonoid A] [DecidableEq I] (S : Finset I) (f : I→A) (g : AddChar A M) :
    g (∑ i∈S,f i) = ∏ i∈S,g (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,AddChar.map_add_eq_mul,ih]

/-- Genuine frequency averaging argument: after the canonical negative
    inverse residue permutation, the product of Fourier characters of
    all divisor conductors is exactly one character modulo the common
    modulus. The frequency combination is the real D/r_i combination. -/
theorem primitive_characters_common_modulus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (hD : Squarefree D) [NeZero D] (r : ι→ℕ) (hr : ∀ i,r i∣D)
    [∀ i,NeZero (r i)] (a : ι→ℤ) (q : ℕ) :
    (∏ i, ZMod.stdAddChar (N:=r i)
        ((a i:ZMod (r i))*squarefreeNegInvPerm (r i) (hD.squarefree_of_dvd (hr i)) (q:ZMod (r i)))) =
      ZMod.stdAddChar (N:=D)
        ((∑ i, ((D/r i:ℕ):ZMod D)*(a i:ZMod D))*squarefreeNegInvPerm D hD (q:ZMod D)) := by
  rw [Finset.sum_mul,addChar_finset_sum_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc,← stdChar_modulus_divisor (hr i),
    map_mul (ZMod.castHom (hr i) (ZMod (r i))),
    map_intCast (ZMod.castHom (hr i) (ZMod (r i))),
    squarefreeNegInv_restrict hD (hr i),
    map_natCast (ZMod.castHom (hr i) (ZMod (r i)))]

#print axioms stdChar_modulus_divisor
#print axioms primitive_characters_common_modulus
end
end Pratt
