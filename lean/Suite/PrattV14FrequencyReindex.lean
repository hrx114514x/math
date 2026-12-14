import Suite.PrattV14PrimeCRT
import Suite.PrattV14FrequencyProduct

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem denom_ne_zero {D r : ℕ} (hD : Squarefree D) (hr : r∣D) : r≠0 := by
  intro H
  subst r
  exact hD.ne_zero (zero_dvd_iff.mp hr)

abbrev primeOccurrences (r : ι → ℕ) {D : ℕ} (p : ↥D.primeFactors) :=
  {i : ι // p.val∣r i}

def transposeFrequencyCRT (D : ℕ) (hD : Squarefree D) (r : ι → ℕ) (hr : ∀ i, r i∣D) :
    ((i : ι) → ZMod (r i)) ≃ ((p : ↥D.primeFactors) → primeOccurrences r p → ZMod p.val) := by
  let E (i : ι) := squarefreeCRT (r i) (hD.squarefree_of_dvd (hr i))
  let P (i : ι) (p : ↥(r i).primeFactors) : ↥D.primeFactors :=
    ⟨p.val,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.prop,
      (Nat.dvd_of_mem_primeFactors p.prop).trans (hr i),hD.ne_zero⟩⟩
  let forward (v : (i : ι) → ZMod (r i)) (p : ↥D.primeFactors) (i : primeOccurrences r p) :
      ZMod p.val := ZMod.castHom i.prop (ZMod p.val) (v i.val)
  let back (u : (p : ↥D.primeFactors) → primeOccurrences r p → ZMod p.val) (i : ι) :=
    (E i).symm (fun p => u (P i p) ⟨i,Nat.dvd_of_mem_primeFactors p.prop⟩)
  refine
    { toFun := forward
      invFun := back
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    funext i
    apply (E i).injective
    change E i (back (forward v) i) = E i (v i)
    rw [show ∀ u, E i (back u i) =
      (fun p => u (P i p) ⟨i,Nat.dvd_of_mem_primeFactors p.prop⟩) by
        intro u; exact (E i).apply_symm_apply _]
    rfl
  · intro u
    funext p i
    let p' : ↥(r i.val).primeFactors :=
      ⟨p.val,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.prop,i.prop,denom_ne_zero hD (hr i.val)⟩⟩
    change E i.val (back u i.val) p' = u p i
    rw [show E i.val (back u i.val) =
      (fun p => u (P i.val p) ⟨i.val,Nat.dvd_of_mem_primeFactors p.prop⟩) from (E i.val).apply_symm_apply _]

@[simp] theorem transposeFrequencyCRT_apply (D : ℕ) (hD : Squarefree D) (r : ι → ℕ)
    (hr : ∀ i, r i∣D) (a : (i : ι) → ZMod (r i)) (p : ↥D.primeFactors) (i : primeOccurrences r p) :
    transposeFrequencyCRT D hD r hr a p i = ZMod.castHom i.prop (ZMod p.val) (a i.val) := rfl

theorem primeOccurrence_sum_canonical (D : ℕ) (r : ι → ℕ) (p : ↥D.primeFactors) (f : ι → ZMod p.val) :
    (∑ i : primeOccurrences r p,f i.val) = ∑ i ∈ Finset.univ.filter (fun i => p.val∣r i),f i := by
  classical
  exact (Finset.sum_subtype (p:=fun i => p.val∣r i) (Finset.univ.filter (fun i => p.val∣r i))
    (fun i => by simp) f).symm

theorem frequency_transposed_iff (D : ℕ) (hD : Squarefree D) (r : ι → ℕ)
    (hr : ∀ i, r i∣D) (a : (i : ι)→ZMod (r i)) :
    D ∣ ∑ i,(a i).val*(D/r i) ↔ ∀ p : ↥D.primeFactors,
      ∑ i : primeOccurrences r p, ((D/r i.val : ℕ):ZMod p.val) *
        transposeFrequencyCRT D hD r hr a p i = 0 := by
  rw [frequency_congruence_iff_local D hD r (fun i => (a i).val) hr]
  have key (p : ↥D.primeFactors) :
      (∑ i : primeOccurrences r p, ((D/r i.val : ℕ):ZMod p.val) *
        transposeFrequencyCRT D hD r hr a p i) =
      ∑ i ∈ Finset.univ.filter (fun i => p.val∣r i),
        ((D/r i : ℕ):ZMod p.val)*((a i).val : ZMod p.val) := by
    rw [← primeOccurrence_sum_canonical]
    apply Finset.sum_congr rfl
    intro i _
    rw [transposeFrequencyCRT_apply]
    congr 1
    letI : NeZero (r i.val) := ⟨denom_ne_zero hD (hr i.val)⟩
    calc
      _ = ZMod.castHom i.prop (ZMod p.val) (((a i.val).val:ℕ):ZMod (r i.val)) :=
        congrArg (ZMod.castHom i.prop (ZMod p.val)) (a i.val).natCast_zmod_val.symm
      _ = _ := map_natCast _ _
  simp_rw [key]
  exact ⟨fun H p => H p.val p.prop,fun H p hp => H ⟨p,hp⟩⟩

#print axioms transposeFrequencyCRT
#print axioms frequency_transposed_iff
end
end Pratt
