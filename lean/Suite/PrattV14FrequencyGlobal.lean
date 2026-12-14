import Suite.PrattV14FrequencyReindex

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem type_primeFactors_restrict {D r : ℕ} (hD : Squarefree D) (hr : r∣D) :
    D.primeFactors.filter (fun p => p∣r) = r.primeFactors := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpr,denom_ne_zero hD hr⟩
  · intro hp
    have hpr := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hpr.trans hr,hD.ne_zero⟩,hpr⟩

/-- The actual original frequency-domain solution count, not just its
    split-coordinate model: no primitivity requirement, one summation
    equation modulo the squarefree common modulus. -/
theorem actual_frequency_count_times_modulus (D : ℕ) (hD : Squarefree D) (r : ι → ℕ)
    (hr : ∀ i, r i∣D) (hcover : ∀ p ∈ D.primeFactors, ∃ i,p∣r i) :
    D * Nat.card {a : (i : ι) → ZMod (r i) // D ∣ ∑ i,(a i).val*(D/r i)}
      = ∏ i, r i := by
  classical
  let P := ↥D.primeFactors
  let I (p : P) := primeOccurrences r p
  let p (j : P) := j.val
  letI (j : P) : Fact (p j).Prime := ⟨Nat.prime_of_mem_primeFactors j.prop⟩
  letI (j : P) : DecidableEq (I j) := inferInstanceAs (DecidableEq {i : ι // j.val∣r i})
  letI (j : P) : Fintype (I j) := inferInstanceAs (Fintype {i : ι // j.val∣r i})
  let a (j : P) (i : I j) : ZMod (p j) := (D/r i.val : ℕ)
  let d (j : P) : I j := ⟨(hcover j.val j.prop).choose,(hcover j.val j.prop).choose_spec⟩
  have hNZ (j : P) : a j (d j) ≠ 0 :=
    (local_frequency_coefficient_nonzero hD (hr (d j).val) j.prop).mpr (d j).prop
  let ec := transposeFrequencyCRT D hD r hr
  let ec' : {a : (i : ι) → ZMod (r i) // D ∣ ∑ i,(a i).val*(D/r i)} ≃
      LocalFrequencySolutions p I a (fun _ => 0) := by
    let C (v : (j : P) → I j → ZMod (p j)) : Prop := ∀ j,
      (∑ i, a j i*v j i) = 0
    let E := ec.subtypeEquiv (q:=C) (frequency_transposed_iff D hD r hr)
    refine E.trans ?_
    exact
      { toFun := fun v j => ⟨v.val j,v.prop j⟩
        invFun := fun v => ⟨fun j => (v j).val,fun j => (v j).prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hD' : (∏ j : P,p j) = D := by
    exact (Finset.prod_coe_sort D.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hD)
  have hM := frequency_count_times_modulus p I a (fun _ => 0) d hNZ
  rw [hD'] at hM
  rw [Nat.card_congr ec', hM]
  calc
    _ = ∏ j : P, ∏ i, if j.val ∣ r i then j.val else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      change j.val ^ Fintype.card {i : ι // j.val∣r i} = _
      calc
        _ = ∏ i ∈ (Finset.univ : Finset ι).filter (fun i => j.val∣r i),j.val := by
          rw [Finset.prod_const,Fintype.card_subtype]
        _ = _ := Finset.prod_filter (fun i => j.val∣r i) (fun _ => j.val)
    _ = ∏ i, ∏ j : P, if j.val∣r i then j.val else 1 := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      calc
        _ = ∏ j ∈ D.primeFactors, if j∣r i then j else 1 :=
          Finset.prod_coe_sort D.primeFactors (fun j => if j∣r i then j else 1)
        _ = ∏ j ∈ D.primeFactors.filter (fun j => j∣r i),j :=
          (Finset.prod_filter (fun j => j∣r i) id).symm
        _ = _ := by rw [type_primeFactors_restrict hD (hr i),
          Nat.prod_primeFactors_of_squarefree (hD.squarefree_of_dvd (hr i))]

#print axioms actual_frequency_count_times_modulus
end
end Pratt
