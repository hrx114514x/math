import Suite.FKSSamplingExecutableCircuit

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {I E : Type} [Fintype I] [DecidableEq E]

def samplingCircuitDen (d : I→ℚ) : ℕ := ∏ i,(d i).den

def samplingIntegralCircuit (d : I→ℚ) (i : I) : ℤ :=
  (d i).num * (samplingCircuitDen d/(d i).den:ℕ)

theorem sampling_circuit_den_pos (d : I→ℚ) : 0<samplingCircuitDen d :=
  Finset.prod_pos (fun i _=>(d i).den_pos)

theorem sampling_integral_circuit_cast (d : I→ℚ) (i : I) :
    (samplingIntegralCircuit d i:ℚ)=(samplingCircuitDen d:ℚ)*d i := by
  have hDvd : (d i).den ∣ samplingCircuitDen d :=
    Finset.dvd_prod_of_mem (fun j=>(d j).den) (Finset.mem_univ i)
  have HC : (((samplingCircuitDen d/(d i).den:ℕ):ℚ))*((d i).den:ℚ)=(samplingCircuitDen d:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hDvd
  have HQ : (d i).num = d i*((d i).den:ℚ) := by
    have hd : (0:ℚ)<(d i).den := by exact_mod_cast (d i).den_pos
    exact (div_eq_iff hd.ne').mp (Rat.num_div_den (d i))
  unfold samplingIntegralCircuit
  rw [Int.cast_mul,Int.cast_natCast]
  rw [HQ,← HC]
  ring

theorem sampling_integral_circuit_preserves (M : I→Finset E) (d : I→ℚ)
    (hPos : ∃ i,0<d i) (hSum : (∑ i,d i)=0)
    (hMarg : ∀ e,(∑ i,if e∈M i then d i else 0)=0) :
    (∃ i,0<samplingIntegralCircuit d i) ∧
      (∑ i,(samplingIntegralCircuit d i:ℚ))=0 ∧
      ∀ e,(∑ i,if e∈M i then (samplingIntegralCircuit d i:ℚ) else 0)=0 := by
  have hD : (0:ℚ)<samplingCircuitDen d := by exact_mod_cast sampling_circuit_den_pos d
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hPos
    refine ⟨i,?_⟩
    have H : (0:ℚ)<(samplingIntegralCircuit d i:ℚ) := by
      rw [sampling_integral_circuit_cast]
      exact mul_pos hD hi
    exact_mod_cast H
  · simp_rw [sampling_integral_circuit_cast]
    rw [← Finset.mul_sum,hSum,mul_zero]
  · intro e
    simp_rw [sampling_integral_circuit_cast,← mul_ite_zero]
    rw [← Finset.mul_sum,hMarg,mul_zero]

#print axioms sampling_integral_circuit_preserves
end FKS
