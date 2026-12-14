import Suite.PrattV14FourierCoset

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- Canonical parametrization of one residue class mod c inside the
    modulus d*c. This connects true uniform coset draws to the Fourier
    average over b:ZMod d, with no appeal to informal uniformity. -/
def modularCosetEquiv (d c : ℕ) [NeZero d] [NeZero c] (k : ℕ) (hk : k<c) :
    ZMod d ≃ {a : ZMod (d*c) // a.val%c=k} := by
  let A (b : ZMod d) := k+c*b.val
  have hA (b : ZMod d) : A b<d*c := by
    have h1 : b.val+1 ≤ d := b.val_lt
    have h2 := Nat.mul_le_mul_left c h1
    rw [Nat.mul_add, Nat.mul_one,Nat.mul_comm c d] at h2
    dsimp only [A]
    omega
  have hM (b : ZMod d) : ((A b : ℕ):ZMod (d*c)).val%c=k := by
    rw [ZMod.val_cast_of_lt (hA b)]
    dsimp only [A]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  let fromCoset (a : {a : ZMod (d*c) // a.val%c=k}) : ZMod d := ((a.val.val/c:ℕ):ZMod d)
  have hlt (a : ZMod (d*c)) : a.val/c < d :=
    (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne c))).mpr a.val_lt
  refine
    { toFun := fun b => ⟨(A b : ZMod (d*c)),hM b⟩
      invFun := fromCoset
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    apply ZMod.val_injective d
    change ((A b : ZMod (d*c)).val/c : ZMod d).val = b.val
    rw [ZMod.val_cast_of_lt (hlt _),ZMod.val_cast_of_lt (hA b)]
    dsimp only [A]
    rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne c)),
      Nat.div_eq_of_lt hk,zero_add]
  · intro a
    apply Subtype.ext
    apply ZMod.val_injective (d*c)
    change (A (fromCoset a):ZMod (d*c)).val = a.val.val
    rw [ZMod.val_cast_of_lt (hA _)]
    dsimp only [A,fromCoset]
    rw [ZMod.val_cast_of_lt (hlt a.val)]
    calc
      _ = (a.val.val%c) + c*(a.val.val/c) :=
        congrArg (fun t : ℕ => t+c*(a.val.val/c)) a.prop.symm
      _ = _ := by rw [Nat.add_comm,Nat.div_add_mod]

@[simp] theorem modularCosetEquiv_apply (d c : ℕ) [NeZero d] [NeZero c] (k : ℕ) (hk : k<c)
    (b : ZMod d) :
    (modularCosetEquiv d c k hk b).val = ((k+c*b.val:ℕ):ZMod (d*c)) := rfl

theorem modularCoset_card (d c : ℕ) [NeZero d] [NeZero c] (k : ℕ) (hk : k<c) :
    Fintype.card {a : ZMod (d*c) // a.val%c=k} = d := by
  rw [← Fintype.card_congr (modularCosetEquiv d c k hk),ZMod.card]

/-- Now explicitly stated as a mean over the literal uniform congruence
    class, in the same variables as the high-moment manuscript. -/
theorem true_frequency_coset_energy (d c k M : ℕ) [NeZero d] [NeZero c] (hk : k<c)
    (S : Finset ℕ) (hS : ∀ m∈S,m≤2*M) :
    (∑ a : {a : ZMod (d*c) // a.val%c=k},
        ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d*c)))‖^2)/
      (Fintype.card {a : ZMod (d*c) // a.val%c=k}:ℝ) ≤ (S.card:ℝ)*(1+((2*M/d:ℕ):ℝ)) := by
  rw [modularCoset_card d c k hk]
  have HH := Fintype.sum_equiv (modularCosetEquiv d c k hk)
    (fun b : ZMod d => ‖∑ m∈S,ZMod.stdAddChar (N:=d*c) ((((k+c*b.val)*m):ℕ):ZMod (d*c))‖^2)
    (fun a : {a : ZMod (d*c) // a.val%c=k} =>
      ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d*c)))‖^2)
    (fun b => by simp only [modularCosetEquiv_apply,Nat.cast_mul])
  rw [← HH]
  exact frequencyCoset_mean_sq_le d c k M S hS

#print axioms modularCoset_card
#print axioms true_frequency_coset_energy
end
end Pratt
