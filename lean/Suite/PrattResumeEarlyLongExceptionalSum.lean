import Suite.PrattResumeEarlyLongExceptionalBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattEarlyDyadIndex (q : ℕ) := (q-1).log2

theorem pratt_early_dyad_index_window (q : ℕ) (h : 2≤q) :
    q∈Finset.Ioc ((2:ℕ)^prattEarlyDyadIndex q) (2*(2:ℕ)^prattEarlyDyadIndex q) := by
  have L := Nat.log2_self_le (by omega : q-1≠0)
  have U : q-1<2^((q-1).log2+1) := Nat.lt_log2_self
  rw [pow_succ,mul_comm] at U
  exact Finset.mem_Ioc.mpr ⟨by unfold prattEarlyDyadIndex; omega,
    by unfold prattEarlyDyadIndex; omega⟩

theorem pratt_early_dyad_index_unique (i q : ℕ)
    (H : q∈Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)) :
    prattEarlyDyadIndex q=i := by
  obtain ⟨L,U⟩:=Finset.mem_Ioc.mp H
  have h0 : q-1≠0 := by
    have : 0<(2:ℕ)^i := by positivity
    omega
  have a : i≤(q-1).log2 := (Nat.le_log2 h0).mpr (by omega)
  have b : (q-1).log2 < i+1 := by
    apply (Nat.log2_lt h0).mpr
    rw [pow_succ,mul_comm]
    omega
  unfold prattEarlyDyadIndex
  omega

theorem pratt_early_summable_from_dyads (F : ℕ→ℝ) (F0 : ∀ q,0≤F q)
    (low : ∀ q,q<2→F q=0) (C : ℝ) (C0 : 0≤C)
    (B : ∀ᶠ i : ℕ in atTop,
      (∑ q∈Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i),F q)≤C/(i:ℝ)^4) :
    Summable F := by
  classical
  let block (i : ℕ) := Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)
  let f (i : ℕ) := ∑ q∈block i,F q
  have f0 (i : ℕ) : 0≤f i := Finset.sum_nonneg (fun q _=>F0 q)
  obtain ⟨I,BI⟩:=eventually_atTop.mp B
  have p : Summable (fun i : ℕ=>C/(i:ℝ)^4) := by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<(4:ℕ))).mul_left C
  have p' := (summable_nat_add_iff I).mpr p
  have pp : Summable f := (summable_nat_add_iff I).mp
    (p'.of_nonneg_of_le (fun i=>f0 (i+I)) (fun i=>BI (i+I) (by omega)))
  apply summable_of_sum_le (c:=∑' i,f i) F0
  intro T
  let N := T.sup prattEarlyDyadIndex+1
  have hq (q : ℕ) (qT : q∈T) : F q=
      ∑ i∈Finset.range N,if prattEarlyDyadIndex q=i then F q else 0 := by
    symm
    have h : prattEarlyDyadIndex q∈Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup qT))
    rw [Finset.sum_eq_single_of_mem (prattEarlyDyadIndex q) h]
    · simp
    · intro i hi ne
      simp [Ne.symm ne]
  calc
    _=∑ q∈T,∑ i∈Finset.range N,if prattEarlyDyadIndex q=i then F q else 0 :=
      Finset.sum_congr rfl hq
    _=∑ i∈Finset.range N,∑ q∈T,if prattEarlyDyadIndex q=i then F q else 0 :=
      Finset.sum_comm
    _≤∑ i∈Finset.range N,f i := by
      apply Finset.sum_le_sum
      intro i _
      have K : (∑ q∈T,if prattEarlyDyadIndex q=i then F q else 0)=
          ∑ q∈T.filter (fun q=>2≤q ∧ prattEarlyDyadIndex q=i),F q := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        by_cases P : 2≤q
        · simp [P]
        · simp [P,low q (by omega)]
      rw [K]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _=>F0 q)
      intro q qf
      obtain ⟨_,P,E⟩:=Finset.mem_filter.mp qf
      simpa only [block,E] using pratt_early_dyad_index_window q P
    _≤_ := pp.sum_le_tsum _ (fun i _=>f0 i)

#print axioms pratt_early_summable_from_dyads
end
end Pratt
