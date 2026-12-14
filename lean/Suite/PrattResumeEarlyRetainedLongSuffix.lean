import Suite.PrattResumeEarlyRetainedDyadSummation
import Suite.PrattResumeEarlyRetainedDyadCover

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyRetainedLongSuffixDyad (Good : ℕ→Prop) (q i : ℕ) : ℝ :=
  let M := (2:ℕ)^i
  let w := Real.log (M:ℝ)
  if Real.log (q:ℝ)≤3*w^(4/3:ℝ)-2*w then
    ∑ j∈Finset.Icc 1 ⌊w^(1/32:ℝ)⌋₊,
      ∑ x∈prattEarlyAffinePrimeRoots M q 1,
        ∑ u∈prattEarlyRetainedFamily Good M q 1 j w x,
          (q:ℝ)/(readPrimePath (q*(M+1+x)+1) u:ℝ)
  else 0

theorem pratt_early_retained_long_suffix_dyad_nonneg (Good : ℕ→Prop) (q i : ℕ) :
    0≤prattEarlyRetainedLongSuffixDyad Good q i := by
  unfold prattEarlyRetainedLongSuffixDyad
  dsimp only
  split
  · exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>by positivity
  · exact le_rfl

theorem pratt_early_retained_long_suffix_uniform (Good : ℕ→Prop) (hGate : PrattEarlyIntermediateGate Good) :
    ∃ I : ℕ,∃ C : ℝ,0<C ∧ ∀ q : ℕ, q.Prime →
      let F := fun i : ℕ=>if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
      Summable F ∧ (∀ i,F i≤C*(prattEarlyDyadLog i)^(-1-(1/128000:ℝ))) := by
  obtain ⟨C,hC,hRow⟩ := pratt_early_retained_multiplier_dyad_row Good hGate
  have hNatPow (i : ℕ) : i+1≤(2:ℕ)^i := by induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  have hPow : Tendsto (fun i : ℕ=>(2:ℕ)^i) atTop atTop := tendsto_atTop.2 (fun b=>by
    filter_upwards [eventually_ge_atTop b] with i hi; exact hi.trans ((Nat.le_succ i).trans (hNatPow i)))
  have hLog := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ=>(m:ℝ)) atTop atTop).comp hPow)
  have hPowNeg := ((tendsto_rpow_neg_atTop (y:=(1/128000:ℝ)) (by norm_num)).comp hLog).eventually_le_const
    (show (0:ℝ)<1/2 by norm_num)
  have H : ∀ᶠ i : ℕ in atTop,
      (∀ q j : ℕ, q.Prime → 0<j →
      let M := (2:ℕ)^i
      let w := Real.log (M:ℝ)
      Real.log (q:ℝ)≤3*w^(4/3:ℝ)-2*w → (j:ℝ)≤w^(1/32:ℝ) →
      (∑ x∈prattEarlyAffinePrimeRoots M q 1,
        ∑ u∈prattEarlyRetainedFamily Good M q 1 j w x,
          (q:ℝ)/(readPrimePath (q*(M+1+x)+1) u:ℝ))≤
        C*w^(-(1:ℝ))*(w^(-(1/128000:ℝ)))^j) ∧
      1≤prattEarlyDyadLog i ∧ (prattEarlyDyadLog i)^(-(1/128000:ℝ))≤1/2 := by
    filter_upwards [hPow.eventually hRow,hLog.eventually_ge_atTop 1,hPowNeg] with i a b c
    exact ⟨a,b,c⟩
  obtain ⟨I,hI⟩ := eventually_atTop.mp H
  refine ⟨I,2*C,by positivity,?_⟩
  intro q hq
  let F := fun i : ℕ=>if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
  have h0 (i : ℕ) : 0≤F i := by
    simp only [F]
    split
    · exact pratt_early_retained_long_suffix_dyad_nonneg _ _ _
    · exact le_rfl
  have hB (i : ℕ) : F i≤(2*C)*(prattEarlyDyadLog i)^(-1-(1/128000:ℝ)) := by
    let M := (2:ℕ)^i
    let w := Real.log (M:ℝ)
    by_cases hi : I ≤ i
    · obtain ⟨hRow,hw,hr⟩ := hI i hi
      have hw0 := zero_lt_one.trans_le hw
      simp only [F,hi,if_true,prattEarlyRetainedLongSuffixDyad]
      split_ifs with hCond
      · let S := Finset.Icc 1 ⌊w^(1/32:ℝ)⌋₊
        have hS (j : ℕ) (hj : j∈S) : 0<j ∧ (j:ℝ)≤w^(1/32:ℝ) := by
          obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
          exact ⟨hl,(Nat.le_floor_iff (by positivity)).mp hu⟩
        refine (Finset.sum_le_sum (fun j hj=>hRow q j hq (hS j hj).1 hCond (hS j hj).2)).trans ?_
        rw [←Finset.mul_sum]
        have HB := pratt_early_retained_geometric_finite (1/128000) w (by norm_num) hw hr S
          (fun j hj=>(hS j hj).1)
        refine (mul_le_mul_of_nonneg_left HB (by positivity : 0≤C*w^(-(1:ℝ)))).trans_eq ?_
        change C*w^(-(1:ℝ))*(2*w^(-(1/128000:ℝ)))=(2*C)*w^(-1-(1/128000:ℝ))
        rw [sub_eq_add_neg,Real.rpow_add (show 0<w from hw0)]
        ring
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg ((2:ℕ)^i)) _)
    · simp only [F,hi,if_false]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg ((2:ℕ)^i)) _)
  exact ⟨((pratt_early_retained_dyad_budget_summable _ (by norm_num : (0:ℝ)<1/128000)).mul_left
    (2*C)).of_nonneg_of_le h0 hB,hB⟩

theorem pratt_early_retained_long_suffix_tends_zero (Good : ℕ→Prop) (hGate : PrattEarlyIntermediateGate Good) :
    ∃ I : ℕ, ∀ ε : ℝ,0<ε→∀ᶠ q : ℕ in atTop,q.Prime →
      let F := fun i : ℕ=>if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
      Summable F ∧ (∑' i,F i)≤ε := by
  obtain ⟨I,C,hC,hRow⟩ := pratt_early_retained_long_suffix_uniform Good hGate
  refine ⟨I,?_⟩
  intro ε hε
  have hT := pratt_early_retained_dyad_scalar_tail (1/128000) C (by norm_num)
  have HE := (tendsto_order.mp hT).2 ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp HE
  let N := max K I
  let b : ℝ := ∑ i∈Finset.range N, (3*(prattEarlyDyadLog i)^(4/3:ℝ))
  have hNat : Tendsto (fun q : ℕ=>(q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hNat).eventually_gt_atTop b] with q hq hPrime
  have hQ : b<Real.log (q:ℝ) := hq
  let F := fun i : ℕ=>if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
  obtain ⟨hS,hU⟩ := hRow q hPrime
  have hZ (i : ℕ) (hi : i<N) : F i=0 := by
    unfold F
    split_ifs with hI
    · unfold prattEarlyRetainedLongSuffixDyad
      apply if_neg
      have H : 3*(prattEarlyDyadLog i)^(4/3:ℝ)≤b :=
        Finset.single_le_sum (f:=fun i=>3*(prattEarlyDyadLog i)^(4/3:ℝ))
          (fun _ _=>mul_nonneg (by norm_num) (Real.rpow_nonneg (show 0≤prattEarlyDyadLog _ from Real.log_natCast_nonneg ((2:ℕ)^_)) _))
          (Finset.mem_range.mpr hi)
      have H0 : 0≤prattEarlyDyadLog i := Real.log_natCast_nonneg ((2:ℕ)^i)
      change ¬Real.log (q:ℝ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ)-2*prattEarlyDyadLog i
      linarith only [hQ,H,H0]
    · rfl
  refine ⟨hS,?_⟩
  have hSplit := hS.sum_add_tsum_nat_add N
  rw [Finset.sum_eq_zero (fun i hi=>hZ i (Finset.mem_range.mp hi)),zero_add] at hSplit
  rw [←hSplit]
  have hCmp := ((summable_nat_add_iff N).mpr
    ((pratt_early_retained_dyad_budget_summable (1/128000) (by norm_num)).mul_left C))
  have hV := hK N (le_max_left _ _)
  simp only [Nat.add_comm N] at hV
  exact (hS.comp_injective (fun _ _ E=>Nat.add_right_cancel E) |>.tsum_le_tsum
    (fun i=>hU (i+N)) hCmp).trans hV.le

#print axioms pratt_early_retained_long_suffix_uniform
#print axioms pratt_early_retained_long_suffix_tends_zero
end
end Pratt
