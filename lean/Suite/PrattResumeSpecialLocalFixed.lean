import Suite.PrattResumeActualExplicitRates
import Suite.PrattResumeScaleUnion

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000

/-- A union of first local bands extending up to F times the small-prime
    log cutoff pays F once. Fixed-second totient inflation is retained
    for the subsequent drop to a small scale. -/
theorem pratt_special_local_fixed (I : Finset ℕ) (Y n h : ℕ) (F : ℝ)
    (hF : 0≤F) (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (hn : n.Coprime (prattCutoffModulus Y))
    (hI : ∀ i∈I,12 ≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤F*Real.log (Y:ℝ)) :
    let A := I.biUnion prattMultiplierIndex
    (∑ m∈A.filter (prattTwoStepLocalTest (prattCutoffModulus Y) n h),1/(m:ℝ))≤
      (2*F*prattPathSieveConstant)*
        (if h=0 then 1 else ((h:ℝ)/(h.totient:ℝ))/Real.log (Y:ℝ)) := by
  classical
  let L := Real.log (Y:ℝ)
  let T := prattTwoStepLocalTest (prattCutoffModulus Y) n h
  let k := if h=0 then 1/L else ((h:ℝ)/(h.totient:ℝ))/L^2
  have hLp : 0<L := (mul_pos (by norm_num) (Real.log_pos (by norm_num))).trans_le hY
  have hk : 0≤k := by unfold k; split <;> positivity
  have hC : 0≤prattPathSieveConstant := by unfold prattPathSieveConstant; positivity
  have hSum : (∑ i∈I,prattScale i)≤2*(F*L) :=
    pratt_scale_sum_le_twice I (F*L) (by positivity) (fun i hi=>(hI i hi).2.2)
  have hFilt : (I.biUnion prattMultiplierIndex).filter T =
      I.biUnion (fun i=>(prattMultiplierIndex i).filter T) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i,hi,hm⟩,hT⟩
      exact ⟨i,hi,hm,hT⟩
    · rintro ⟨i,hi,hm,hT⟩
      exact ⟨⟨i,hi,hm⟩,hT⟩
  have hDis : Set.PairwiseDisjoint (↑I) (fun i=>(prattMultiplierIndex i).filter T) := by
    intro i _ j _ h
    exact (pratt_multiplier_index_disjoint i j h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  change (∑ m∈(I.biUnion prattMultiplierIndex).filter T,1/(m:ℝ))≤_
  rw [hFilt,Finset.sum_biUnion hDis]
  calc
    _ ≤ ∑ i∈I,prattPathSieveConstant*prattScale i*k := by
      apply Finset.sum_le_sum
      intro i hi
      have H := pratt_fixed_second_local_index i n h Y (hI i hi).1 hY hYp hn
      dsimp only at H
      rw [min_eq_right (hI i hi).2.1] at H
      exact H.trans (pratt_fixed_index_rate_rewrite i h L hLp)
    _ = (prattPathSieveConstant*k)*(∑ i∈I,prattScale i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ (prattPathSieveConstant*k)*(2*(F*L)) :=
      mul_le_mul_of_nonneg_left hSum (mul_nonneg hC hk)
    _ = _ := by
      unfold k
      by_cases hh : h=0
      · rw [if_pos hh,if_pos hh]; field_simp [hLp.ne'] <;> ring
      · rw [if_neg hh,if_neg hh]
        have hφ : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh)
        field_simp [hLp.ne',hφ.ne']
        <;> ring

#print axioms pratt_special_local_fixed
end
end Pratt
