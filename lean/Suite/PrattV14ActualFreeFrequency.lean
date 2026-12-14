import Suite.PrattV14FrequencyGlobal

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ActualFrequencySolution (D : ℕ) (r : ι→ℕ) :=
  {a : (i : ι)→ZMod (r i) // D ∣ ∑ i,(a i).val*(D/r i)}

abbrev ActualFreeFrequency (D : ℕ) (r : ι→ℕ)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p) :=
  (p : ↥D.primeFactors)→{i : primeOccurrences r p // i≠d p}→ZMod p.val

/-- Global actual congruence solutions are equivalent to the full product
    of prime cells outside any prescribed dependent occurrence. -/
def actualFrequencyFreeEquiv (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (d : (p : ↥D.primeFactors)→primeOccurrences r p) :
    ActualFrequencySolution D r ≃ ActualFreeFrequency D r d := by
  classical
  let P := ↥D.primeFactors
  let p (j : P) := j.val
  let I (j : P) := primeOccurrences r j
  letI (j : P) : Fact (p j).Prime := ⟨Nat.prime_of_mem_primeFactors j.prop⟩
  letI (j : P) : DecidableEq (I j) := inferInstanceAs (DecidableEq {i : ι // j.val∣r i})
  letI (j : P) : Fintype (I j) := inferInstanceAs (Fintype {i : ι // j.val∣r i})
  let a (j : P) (i : I j) : ZMod (p j) := (D/r i.val:ℕ)
  have hNZ (j : P) : a j (d j) ≠ 0 :=
    (local_frequency_coefficient_nonzero hD (hr (d j).val) j.prop).mpr (d j).prop
  let C (v : (j : P)→I j→ZMod (p j)) : Prop := ∀ j, (∑ i,a j i*v j i)=0
  let e0 := (transposeFrequencyCRT D hD r hr).subtypeEquiv (q:=C) (frequency_transposed_iff D hD r hr)
  let e1 : {v : (j : P)→I j→ZMod (p j) // C v} ≃ LocalFrequencySolutions p I a (fun _ => 0) :=
    { toFun := fun v j => ⟨v.val j,v.prop j⟩
      invFun := fun v => ⟨fun j=>(v j).val,fun j=>(v j).prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e0.trans e1).trans (frequencyProductEquiv p I a (fun _=>0) d hNZ)

theorem actualFrequencyFreeEquiv_apply (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (a : ActualFrequencySolution D r) (p : ↥D.primeFactors)
    (i : {i : primeOccurrences r p // i≠d p}) :
    actualFrequencyFreeEquiv D hD r hr d a p i =
      ZMod.castHom i.val.prop (ZMod p.val) (a.val i.val.val) := rfl

/-- An unfrozen free cell is exactly the corresponding literal residue
    of the reconstructed original frequency. -/
theorem actualFrequencyFreeEquiv_inverse_free (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (f : ActualFreeFrequency D r d) (p : ↥D.primeFactors)
    (i : {i : primeOccurrences r p // i≠d p}) :
    ZMod.castHom i.val.prop (ZMod p.val)
      (((actualFrequencyFreeEquiv D hD r hr d).symm f).val i.val.val) = f p i := by
  rw [← actualFrequencyFreeEquiv_apply D hD r hr d,
    Equiv.apply_symm_apply]

/-- Every local residue depends only on its own prime's free row.
    This also covers the reconstructed dependent occurrence. -/
theorem actualFrequencyFreeEquiv_inverse_prime_row (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (f g : ActualFreeFrequency D r d) (p : ↥D.primeFactors) (i : primeOccurrences r p)
    (h : f p=g p) :
    ZMod.castHom i.prop (ZMod p.val) (((actualFrequencyFreeEquiv D hD r hr d).symm f).val i.val) =
    ZMod.castHom i.prop (ZMod p.val) (((actualFrequencyFreeEquiv D hD r hr d).symm g).val i.val) := by
  classical
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  let a (j : primeOccurrences r p) : ZMod p.val := (D/r j.val:ℕ)
  let A := affineFiberEquiv a (d p) ((local_frequency_coefficient_nonzero hD
    (hr (d p).val) p.prop).mpr (d p).prop) (0:ZMod p.val)
  let E := actualFrequencyFreeEquiv D hD r hr d
  let F := transposeFrequencyCRT D hD r hr
  have HX (x : ActualFreeFrequency D r d) :
      ∑ j,a j*(F (E.symm x).val p j) = 0 :=
    (frequency_transposed_iff D hD r hr (E.symm x).val).mp (E.symm x).prop p
  let v := (⟨F (E.symm f).val p,HX f⟩ : {v : primeOccurrences r p→ZMod p.val // ∑ j,a j*v j=0})
  let w := (⟨F (E.symm g).val p,HX g⟩ : {v : primeOccurrences r p→ZMod p.val // ∑ j,a j*v j=0})
  have HH : A v=A w := by
    funext j
    change ZMod.castHom j.val.prop (ZMod p.val) ((E.symm f).val j.val.val) =
      ZMod.castHom j.val.prop (ZMod p.val) ((E.symm g).val j.val.val)
    rw [actualFrequencyFreeEquiv_inverse_free D hD r hr d f p j,
      actualFrequencyFreeEquiv_inverse_free D hD r hr d g p j]
    exact congrFun h j
  exact congrArg (fun v : {v : primeOccurrences r p→ZMod p.val // ∑ j,a j*v j=0}=>v.val i)
    (A.injective HH)

#print axioms actualFrequencyFreeEquiv_apply
#print axioms actualFrequencyFreeEquiv_inverse_free
#print axioms actualFrequencyFreeEquiv_inverse_prime_row
end
end Pratt
