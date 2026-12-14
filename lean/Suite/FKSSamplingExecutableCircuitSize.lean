import Suite.FKSSamplingExecutableCircuitCramer

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingCircuitPivotBound (m : ℕ) : ℕ :=
  (samplingCircuitCoeffBound m (m+2))^(m+3)

theorem sampling_circuit_pivot_bound_pos (m : ℕ) : 0<samplingCircuitPivotBound m :=
  pow_pos (sampling_circuit_coeff_bound_pos _ _) _

private theorem rat_reduced_bounds (r : ℚ) (X D B : ℤ) (hD : 0<D) (hDB : D≤B)
    (hX : |X|≤B) (hr : r=(X:ℚ)/(D:ℚ)) :
    |r.num|≤B ∧ (r.den:ℤ)≤B := by
  obtain ⟨c,hX',hD'⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den X hD.ne'
  rw [← hr] at hX' hD'
  have hd : (0:ℤ)<r.den := by exact_mod_cast r.den_pos
  have hc : 0<c := by
    rw [hD'] at hD
    exact (mul_pos_iff_of_pos_right hd).mp hD
  refine ⟨?_,?_⟩
  · calc
      |r.num| = 1*|r.num| := (one_mul _).symm
      _ ≤ c*|r.num| := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      _ = |X| := by rw [hX',abs_mul,abs_of_pos hc]
      _ ≤ B := hX
  · rw [hD'] at hDB
    exact (le_mul_of_one_le_left hd.le (by omega)).trans hDB

/-- Bit growth of the literal integer clearing, not an arbitrary
existential replacement direction. The extra factor over the product
of reduced denominators bounds the reduced numerator. -/
theorem sampling_exec_circuit_integer_size {k : ℕ} (cols : List E) (hCols : ∀ e,e∈cols)
    (M : Fin k→Finset E) (hk : Fintype.card E+1<k) (d : Fin k→ℚ)
    (hd : samplingExecCircuit cols M=some d) :
    ∀ i, |samplingIntegralCircuit d i|≤
      ((samplingCircuitCoeffBound (Fintype.card E) k)^(k+1):ℕ) := by
  let B := samplingCircuitCoeffBound (Fintype.card E) k
  obtain ⟨D,X,hD,hDB,hX,hEq⟩ := sampling_exec_circuit_cramer cols hCols M hk d hd
  have hR (i : Fin k) := rat_reduced_bounds (d i) (X i) D (B:ℤ) hD hDB (hX i) (hEq i)
  have hProd : samplingCircuitDen d≤B^k := by
    unfold samplingCircuitDen
    calc
      _ ≤ ∏ _ : Fin k,B := Finset.prod_le_prod' (fun j _=>by exact_mod_cast (hR j).2)
      _ = _ := by simp
  intro i
  have hFrac : ((samplingCircuitDen d/(d i).den:ℕ):ℤ)≤((B^k:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_le_self (samplingCircuitDen d) (d i).den).trans hProd
  unfold samplingIntegralCircuit
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((samplingCircuitDen d/(d i).den:ℕ):ℤ)),pow_succ,
    Nat.cast_mul]
  exact (mul_le_mul (hR i).1 hFrac (by positivity) (by positivity)).trans_eq (mul_comm _ _)

#print axioms sampling_exec_circuit_integer_size
end FKS
