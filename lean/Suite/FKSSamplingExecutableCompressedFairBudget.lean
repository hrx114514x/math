import Suite.FKSSamplingExecutableCompressionBits
import Suite.FKSSamplingExecutableTicketBridge
import Suite.FKSSamplingFairPolynomialBudget

namespace FKS
open LeanSuite.SamplingRejection LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingCompressionPivotBits (m : ℕ) : ℕ := 2*(m+2)*(m+2)*(m+3)

theorem sampling_circuit_pivot_power_two (m : ℕ) :
    samplingCircuitPivotBound m≤2^samplingCompressionPivotBits m := by
  let k := m+2
  have hk : k≤2^k := (Nat.lt_two_pow_self (n := k)).le
  have hM : m+1≤2^k := (by omega : m+1≤k).trans hk
  have HF : k.factorial≤(2^k)^k :=
    (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
  have HP : (m+1)^k≤(2^k)^k := Nat.pow_le_pow_left hM k
  have HC : samplingCircuitCoeffBound m k≤2^(2*k*k) := by
    unfold samplingCircuitCoeffBound
    calc
      _ ≤ (2^k)^k*(2^k)^k := Nat.mul_le_mul HF HP
      _ = 2^(2*k*k) := by rw [← pow_mul,← pow_add]; congr 1; ring
  change samplingCircuitCoeffBound m k^(m+3)≤_
  exact (Nat.pow_le_pow_left HC (m+3)).trans_eq (by
    rw [← pow_mul]
    rfl)

/-- Exact fair-bit sampler after the actual m+1 support compression,
with a bound polynomial in the uncompressed list budget and input bit
parameters. This is a count of bits drawn *after* list construction. -/
theorem ordinary_exec_compressed_fair_bits_finite_budget (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let U := samplingOrdinarySizeBudget E n
    let bits := samplingFairGridBudget q V n+samplingCompressionPivotBits (Fintype.card E)*U
    ∃ (L : List (SamplingAtom E)) (G : ℕ),
      samplingExecOrdinaryCompressed ed q n verts=some (L,G) ∧
      SamplingListProbability ed L ∧ L.length≤Fintype.card E+1 ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      let A := samplingTicketSize L
      let C := samplingTicketCounts L
      0<A ∧ C.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ Matching ed M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L C e:ℝ) / (roundSize A:ℝ)^(k+1)))=
          (rationalDiscount (ed e).card*q e:ℚ)) ∧
      ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(bits:ℝ)*(Fintype.card E+1:ℕ) := by
  intro U bits
  obtain ⟨L,G,D,hRun,hL,hLen,hMarg,hG,hGB,hD,hDB,hGrid⟩ :=
    sampling_exec_ordinary_compressed_grid_bound ed q n hn verts hVerts hE hr hq
  have hGpow : G≤2^(samplingCompressionPivotBits (Fintype.card E)*U) := by
    refine hGB.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (sampling_circuit_pivot_power_two _) U
  have hDpow : D≤2^samplingFairGridBudget q V n :=
    hDB.trans ((ordinary_grid_numeric_bits ed q n).trans
      (Nat.pow_le_pow_right (by decide) (sampling_ordinary_grid_budget_le ed q n hE)))
  have hDG : D*G≤2^bits := by
    unfold bits
    rw [pow_add]
    exact Nat.mul_le_mul hDpow hGpow
  have hLog : Nat.clog 2 (D*G)≤bits :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp hDG
  have hLog' : (Nat.clog 2 (D*G):ℝ)≤(bits:ℝ) := by exact_mod_cast hLog
  have hLen' : (L.length:ℝ)≤((Fintype.card E+1:ℕ):ℝ) := by exact_mod_cast hLen
  have hw (w : ℚ) (hw : w∈L.map Prod.fst) : denominatorGrid (D*G) w := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact hGrid a ha
  obtain ⟨hA,hC,hRead,hRej,_⟩ := sampling_ticket_reader_correct ed L hL
  refine ⟨L,G,hRun,hL,hLen,hMarg,hA,hC,hRead,
    (fun e=>(hRej e).trans (congrArg Rat.cast (hMarg e))),?_⟩
  have HB := grid_fair_sampler_expected_bits (D*G) (Nat.mul_pos hD hG) (L.map Prod.fst) hw
  simp only [List.length_map] at HB
  apply HB.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hLog' (by norm_num)) hLen' (by positivity) (by positivity)

#print axioms ordinary_exec_compressed_fair_bits_finite_budget
end FKS
