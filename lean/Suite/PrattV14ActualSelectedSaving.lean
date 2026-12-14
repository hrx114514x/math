import Suite.PrattV14ActualSelectedCosets
import Suite.PrattV14MomentCosetSaving
import Suite.PrattV14MomentIndependentGain

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

abbrev LiteralSelectedCoset (r c k : ℕ) := {a : ZMod r // a.val%c=k}

theorem actualCoset_mean_saving_of_modulus (d c r k M : ℕ)
    [NeZero d] [NeZero c] [NeZero r] [fCoset : Fintype (LiteralSelectedCoset r c k)]
    (hr : d*c=r) (hk : k<c)
    (S : Finset ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hBd : B≤d) :
    (∑ a : LiteralSelectedCoset r c k,
      ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod r))‖)/
      (Fintype.card (LiteralSelectedCoset r c k):ℝ) ≤ Real.sqrt 6*(M:ℝ)/Real.sqrt B := by
  subst r
  have hE : fCoset = Subtype.fintype (fun a : ZMod (d*c) => a.val%c=k) := Subsingleton.elim _ _
  rw [hE]
  exact true_frequency_coset_saving d c k M hk S hS hcard B hB1 hBM hBd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The source square-root gain on each actual selected block, not
    merely on an abstract or assumed coset. -/
theorem actualSelected_mean_saving (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (a : (i : ι)→ZMod (r i)) (i : ι)
    [NeZero (r i)] [Fintype (ActualSelectedResidue D r T a i)]
    (S : Finset ℕ) (M : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hBd : B≤sharedFrequencyModulus r T i) :
    (∑ v : ActualSelectedResidue D r T a i,
      ‖∑ m∈S,ZMod.stdAddChar (v.val*(m:ZMod (r i)))‖)/
      (Fintype.card (ActualSelectedResidue D r T a i):ℝ) ≤
        Real.sqrt 6*(M:ℝ)/Real.sqrt B := by
  classical
  let d := sharedFrequencyModulus r T i
  let c := unsharedFrequencyModulus r T i
  let k := (a i).val%c
  have hM := shared_modulii_mul r T i (hD.squarefree_of_dvd (hr i))
  letI : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  letI : NeZero d := ⟨fun h => NeZero.ne (r i) (by change d*c=r i at hM; simpa [h] using hM.symm)⟩
  letI : NeZero c := ⟨fun h => NeZero.ne (r i) (by change d*c=r i at hM; simpa [h] using hM.symm)⟩
  let e : ActualSelectedResidue D r T a i ≃ LiteralSelectedCoset (r i) c k :=
    actualSelectedCosetEquiv D hD r hr T a i
  letI : Fintype (LiteralSelectedCoset (r i) c k) := Fintype.ofEquiv _ e
  have H := actualCoset_mean_saving_of_modulus d c (r i) k M hM
    (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne c))) S hS hcard B hB1 hBM hBd
  have HS : (∑ v : ActualSelectedResidue D r T a i,
    ‖∑ m∈S,ZMod.stdAddChar (v.val*(m:ZMod (r i)))‖) =
      ∑ v : LiteralSelectedCoset (r i) c k,‖∑ m∈S,ZMod.stdAddChar (v.val*(m:ZMod (r i)))‖ :=
    Fintype.sum_equiv e _ _ (fun _=>rfl)
  rw [HS,Fintype.card_congr e]
  exact H

#print axioms actualSelected_mean_saving
end
end Pratt
