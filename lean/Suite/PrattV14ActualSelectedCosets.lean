import Suite.PrattV14ActualSelectedFiber
import Suite.PrattV14FrequencySharedModuli

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actualSelectedResidue_iff_complement (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (a : (i : ι)→ZMod (r i)) (i : ι) (v : ZMod (r i)) :
    (∀ p : ↥D.primeFactors, ∀ h : p.val∣r i, ¬outsidePrimeOccurrence r T p.val →
      ZMod.castHom h (ZMod p.val) v=ZMod.castHom h (ZMod p.val) (a i)) ↔
    v.val%(unsharedFrequencyModulus r T i)=(a i).val%(unsharedFrequencyModulus r T i) := by
  classical
  let j := r i
  let c := unsharedFrequencyModulus r T i
  have hj := hD.squarefree_of_dvd (hr i)
  have hc : c∣r i := (shared_modulii_mul r T i hj) ▸ dvd_mul_left c (sharedFrequencyModulus r T i)
  letI : NeZero (r i) := ⟨hj.ne_zero⟩
  letI : NeZero c := ⟨(hj.squarefree_of_dvd hc).ne_zero⟩
  have Hcast (w : ZMod (r i)) : ZMod.castHom hc (ZMod c) w = (w.val:ZMod c) := by
    calc
      _ = ZMod.castHom hc (ZMod c) ((w.val:ℕ):ZMod (r i)) :=
        congrArg (ZMod.castHom hc (ZMod c)) w.natCast_zmod_val.symm
      _ = _ := map_natCast _ _
  have HE := unshared_prime_agreement_iff_reduction r T i hj v (a i)
  change (ZMod.castHom hc (ZMod c) v = ZMod.castHom hc (ZMod c) (a i)) ↔ _ at HE
  rw [Hcast,Hcast,ZMod.eq_iff_modEq_nat] at HE
  change (v.val%c=(a i).val%c) ↔ _ at HE
  rw [HE]
  constructor
  · intro H p
    have hp : p.val∈(r i).primeFactors := unsharedPrimeSet_subset r T i p.prop
    have hpD : p.val∈D.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans (hr i),hD.ne_zero⟩
    have hnot : ¬outsidePrimeOccurrence r T p.val := (Finset.mem_filter.mp p.prop).2
    exact H ⟨p.val,hpD⟩ (Nat.dvd_of_mem_primeFactors hp) hnot
  · intro H p hp hnot
    have hp' : p.val∈(r i).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors p.prop,hp,hj.ne_zero⟩
    let q : ↥(unsharedPrimeSet r T i) := ⟨p.val,Finset.mem_filter.mpr ⟨hp',hnot⟩⟩
    exact H q

/-- Exact identification of a selected frozen-frequency block with
    the literal one-residue class used in the coset Fourier theorem. -/
def actualSelectedCosetEquiv (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (a : (i : ι)→ZMod (r i)) (i : ι) :
    ActualSelectedResidue D r T a i ≃
      {v : ZMod (r i) // v.val%(unsharedFrequencyModulus r T i)=
        (a i).val%(unsharedFrequencyModulus r T i)} :=
  (Equiv.refl (ZMod (r i))).subtypeEquiv
    (actualSelectedResidue_iff_complement D hD r hr T a i)

@[simp] theorem actualSelectedCosetEquiv_apply_val (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (a : (i : ι)→ZMod (r i)) (i : ι)
    (v : ActualSelectedResidue D r T a i) :
    (actualSelectedCosetEquiv D hD r hr T a i v).val = v.val := rfl

#print axioms actualSelectedResidue_iff_complement
#print axioms actualSelectedCosetEquiv
end
end Pratt
