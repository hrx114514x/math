import Suite.FKSSamplingCapacityUniformFrontWidths
import Suite.FKSSamplingCapacityCircleRunWidths
import Suite.FKSSamplingCapacityRationalCompressionWidths

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- One common exponent for the widths verified across the capacity
frontend, cyclic restoration and the non-Gaussian final compressor.
Uses the ordinary clone engine's proved polynomial output-grid bound;
this does not replace its separate intermediate-width audit. -/
def capGridTrackedCapacityWidth (E V : Type) [Fintype E] [Fintype V] (n bits : ℕ) : ℕ :=
  let m := Fintype.card E
  let d := capGridRationalDrawBudget n bits
  let U := capGridBaseListEnvelope n+Fintype.card V*m
  (1+m+bits)+(m+d)+(1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m))

theorem cap_grid_common_capacity_width_dominates (ed : E→Finset V) (q : E→ℚ) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let n := capGridSize V b
    let D := capGridInputDen q
    let bits := samplingInputDenBits q
    let U := capGridFinalListEnvelope E V b
    let d := capGridRationalDrawBudget n bits
    let W := capGridTrackedCapacityWidth E V n bits
    1+Nat.clog 2 b+Nat.clog 2 D≤W ∧
    Nat.clog 2 m+Nat.clog 2 D+
      (capGridBaseListEnvelope n)*capGridCloneBitBudget n (D.log2+1)≤W ∧
    1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m)≤W ∧
    capGridCloneBitBudget n (D.log2+1)≤W := by
  intro m b n D bits U d W
  have hb : b≤m := by
    change (capGridBigLabels ed (capGridInputMass q)).length≤Fintype.card E
    unfold capGridBigLabels
    rw [Finset.length_sort]
    exact Finset.card_le_univ _
  have hm : Nat.clog 2 m≤m :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp (Nat.lt_two_pow_self (n:=m)).le
  have hb' : Nat.clog 2 b≤m := (Nat.clog_mono_right 2 hb).trans hm
  have hDpow : D≤2^bits := by
    change capGridInputDen q≤_
    rw [cap_grid_input_den_eq]
    exact (sampling_input_den_bit_bound q).2
  have hc : Nat.clog 2 D≤bits :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp hDpow
  have hl : D.log2≤bits := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (cap_grid_input_den_pos q).ne').mpr
    exact hDpow.trans_lt (by
      rw [pow_succ]
      have HP : 0<(2:ℕ)^bits := Nat.pow_pos (by decide)
      omega)
  have hd : Nat.clog 2 D+(capGridBaseListEnvelope n)*capGridCloneBitBudget n (D.log2+1)≤d := by
    unfold d capGridRationalDrawBudget capGridBaseListEnvelope
    rw [pow_two]
    unfold capGridCloneBitBudget
    gcongr
  have hWE : W=(1+m+bits)+(m+d)+(1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m)) := rfl
  have hW1 : 1+m+bits≤W := by rw [hWE]; omega
  have hW2 : m+d≤W := by rw [hWE]; omega
  have hW3 : 1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m)≤W := by
    rw [hWE]
    omega
  have hBT : 1≤capGridBaseListEnvelope n := by
    unfold capGridBaseListEnvelope
    have H := Nat.mul_pos (Nat.succ_pos n) (show 0<1+samplingExplicitFuel n+n+n*n by omega)
    exact (show 1≤(n+1)*(1+samplingExplicitFuel n+n+n*n) from H).trans (Nat.le_add_right _ _)
  have hProd : capGridCloneBitBudget n (D.log2+1)≤
      capGridBaseListEnvelope n*capGridCloneBitBudget n (D.log2+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (capGridCloneBitBudget n (D.log2+1)) hBT
  have hBox : capGridCloneBitBudget n (D.log2+1)≤W :=
    hProd.trans ((Nat.le_add_left _ _).trans (hd.trans ((Nat.le_add_left _ _).trans hW2)))
  refine ⟨?_,?_,hW3,hBox⟩
  · exact (Nat.add_le_add (Nat.add_le_add_left hb' _) hc).trans hW1
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add hm hd).trans hW2

#print axioms cap_grid_common_capacity_width_dominates
end FKS
