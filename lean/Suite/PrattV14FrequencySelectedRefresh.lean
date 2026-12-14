import Suite.PrattV14ActualFreeFrequency

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def outsidePrimeOccurrence (r : ι→ℕ) (T : Finset ι) (p : ℕ) : Prop :=
  ∃ i∉T,p∣r i

def chooseOutsideDependent (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (hCover : ∀ p∈D.primeFactors,∃ i,p∣r i) :
      (p : ↥D.primeFactors)→primeOccurrences r p := fun p=> by
  classical
  by_cases h : outsidePrimeOccurrence r T p.val
  · exact ⟨h.choose,h.choose_spec.2⟩
  · exact ⟨(hCover p.val p.prop).choose,(hCover p.val p.prop).choose_spec⟩

theorem chooseOutsideDependent_outside (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (hCover : ∀ p∈D.primeFactors,∃ i,p∣r i) (p : ↥D.primeFactors)
    (h : outsidePrimeOccurrence r T p.val) :
    (chooseOutsideDependent D r T hCover p).val∉T := by
  classical
  unfold chooseOutsideDependent
  rw [dif_pos h]
  exact h.choose_spec.1

/-- Update exactly the selected prime cells that also have an outside
    occurrence. Since those dependent coordinates are outside, every
    updated cell is an actual free coordinate. -/
def refreshSelectedFree (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (base : ActualFreeFrequency D r d) (v : (i : ι)→ZMod (r i)) :
    ActualFreeFrequency D r d := fun p i=> by
  classical
  exact if i.val.val∈T ∧ outsidePrimeOccurrence r T p.val then
    ZMod.castHom i.val.prop (ZMod p.val) (v i.val.val) else base p i

theorem refreshSelectedFree_local_inside (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hDout : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d) (v : (i : ι)→ZMod (r i))
    (p : ↥D.primeFactors) (i : primeOccurrences r p) (hi : i.val∈T)
    (hp : outsidePrimeOccurrence r T p.val) :
    ZMod.castHom i.prop (ZMod p.val)
      (((actualFrequencyFreeEquiv D hD r hr d).symm (refreshSelectedFree D r T d base v)).val i.val) =
        ZMod.castHom i.prop (ZMod p.val) (v i.val) := by
  have hne : i≠d p := fun hh=>hDout p hp (hh ▸ hi)
  rw [actualFrequencyFreeEquiv_inverse_free D hD r hr d _ p ⟨i,hne⟩]
  simp [refreshSelectedFree,hi,hp]

theorem refreshSelectedFree_local_unshared (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (base : ActualFreeFrequency D r d) (v : (i : ι)→ZMod (r i))
    (p : ↥D.primeFactors) (i : primeOccurrences r p) (hp : ¬outsidePrimeOccurrence r T p.val) :
    ZMod.castHom i.prop (ZMod p.val)
      (((actualFrequencyFreeEquiv D hD r hr d).symm (refreshSelectedFree D r T d base v)).val i.val) =
      ZMod.castHom i.prop (ZMod p.val) ((((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val)) := by
  apply actualFrequencyFreeEquiv_inverse_prime_row
  funext j
  simp [refreshSelectedFree,hp]

/-- A compatible tuple of desired selected residues is genuinely
    realizable by independent free-cell updates. No uniformity or
    independence of the original primitive frequencies is assumed. -/
theorem refreshSelectedFree_realizes (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hDout : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d) (v : (i : ι)→ZMod (r i))
    (hV : ∀ p : ↥D.primeFactors, ∀ i : primeOccurrences r p, i.val∈T →
      ¬outsidePrimeOccurrence r T p.val →
      ZMod.castHom i.prop (ZMod p.val) (v i.val) =
      ZMod.castHom i.prop (ZMod p.val) (((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val)) :
    ∀ i∈T,
      ((actualFrequencyFreeEquiv D hD r hr d).symm (refreshSelectedFree D r T d base v)).val i=v i := by
  intro i hi
  let E := squarefreeCRT (r i) (hD.squarefree_of_dvd (hr i))
  apply E.injective
  funext p
  let p' : ↥D.primeFactors := ⟨p.val,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors p.prop,(Nat.dvd_of_mem_primeFactors p.prop).trans (hr i),hD.ne_zero⟩⟩
  let k : primeOccurrences r p' := ⟨i,Nat.dvd_of_mem_primeFactors p.prop⟩
  change ZMod.castHom k.prop (ZMod p'.val)
      (((actualFrequencyFreeEquiv D hD r hr d).symm (refreshSelectedFree D r T d base v)).val i) =
    ZMod.castHom k.prop (ZMod p'.val) (v i)
  by_cases hp : outsidePrimeOccurrence r T p'.val
  · exact refreshSelectedFree_local_inside D hD r hr T d hDout base v p' k hi hp
  · exact (refreshSelectedFree_local_unshared D hD r hr T d base v p' k hp).trans
      (hV p' k hi hp).symm

#print axioms chooseOutsideDependent_outside
#print axioms refreshSelectedFree_realizes
end
end Pratt
