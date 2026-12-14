import Suite.PrattResumeEarlyRealDyad
import Suite.PrattResumeEarlyPowerGridTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4200000

/-- Sum of literal real-σ multiplier dyads above index cutoff a. -/
theorem pratt_early_actual_dyad_tail_sum (σ : ℝ) (hσ : 0<σ)
    (q a : ℕ) (hq : q.Prime) (ha : 0<a) (S : Finset ℕ) (hS : ∀ i∈S,a ≤ i) :
    (∑ i∈S,prattEarlyRealDyad σ q (2^(i+1)))≤
      (250000*Real.exp 2)*Real.log q^σ*Real.log 2^(-σ-1)*((a:ℝ)^(-σ)/σ) := by
  let C : ℝ := 250000*Real.exp 2
  let u := Real.log (q:ℝ)
  let l := Real.log 2
  have hl : 0<l := Real.log_pos (by norm_num)
  have hu : 0<u := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hC : 0≤C := by positivity
  calc
    _ ≤ ∑ i∈S, (C*u^σ*l^(-σ-1))*((i+1:ℕ):ℝ)^(-σ-1) := by
      apply Finset.sum_le_sum
      intro i _
      have hM : 2≤(2:ℕ)^(i+1) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i+1 by omega)
      have hB := pratt_early_actual_dyad_sieve_tail σ hσ q (2^(i+1)) hq hM
      apply hB.trans_eq
      have hLog : Real.log (((2:ℕ)^(i+1):ℕ):ℝ)=((i+1:ℕ):ℝ)*l := by
        rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      rw [hLog,div_eq_mul_inv,← Real.rpow_neg (by positivity : (0:ℝ)≤((i+1:ℕ):ℝ)*l)]
      rw [Real.mul_rpow (by positivity) hl.le]
      change C*u^σ*(((i+1:ℕ):ℝ)^(-(σ+1))*l^(-(σ+1))) = _
      rw [show -(σ+1) = -σ-1 by ring]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (pratt_early_power_grid_tail σ hσ S a ha hS)
        (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg hl.le _))

/-- A finite actual multiplier set with log m≥V falls into the tail
of the unconditional pointwise successor bound. -/
theorem pratt_early_actual_multiplier_tail (σ V : ℝ) (hσ : 0<σ)
    (hV : 4*Real.log 2≤V) (q : ℕ) (hq : q.Prime)
    (T : Finset ℕ) (hT : ∀ m∈T,3≤m∧(m*q+1).Prime∧V≤Real.log m) :
    (∑ m∈T,prattEarlyWeightRatio σ q (m*q+1))≤
      (250000*Real.exp 2)*Real.log q^σ*Real.log 2^(-σ-1)*((V/(2*Real.log 2))^(-σ)/σ) := by
  classical
  let f (m : ℕ) := (m-1).log2-1
  let S := T.image f
  let w (m : ℕ) := prattEarlyWeightRatio σ q (m*q+1)
  let l := Real.log 2
  let a := ⌈V/(2*l)⌉₊
  have hl : 0<l := Real.log_pos (by norm_num)
  have hV0 : 0<V := (by positivity : 0<4*l).trans_le hV
  have hA0 : 0<V/(2*l) := div_pos hV0 (by positivity)
  have ha : 0<a := by
    have H : (0:ℝ)<(a:ℝ) := hA0.trans_le (Nat.le_ceil _)
    exact_mod_cast H
  have hDy (m : ℕ) (hm : m∈T) : 2^(f m+1)<m ∧ m≤2*(2^(f m+1)) := by
    have hM3 := (hT m hm).1
    have hmN : m-1≠0 := by omega
    have hm2 : 2≤m-1 := by omega
    have hd : 1≤(m-1).log2 := (Nat.le_log2 hmN).mpr (by simpa using hm2)
    have hF : f m+1=(m-1).log2 := by unfold f; omega
    rw [hF]
    have hD := Nat.log2_self_le hmN
    have hD' : m-1<2^((m-1).log2+1) := Nat.lt_log2_self
    rw [pow_succ,mul_comm] at hD'
    omega
  have hSa (i : ℕ) (hi : i∈S) : a ≤ i := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have hM0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (hT m hm).1; omega)
    have H := Real.log_le_log hM0 (show (m:ℝ)≤((2*(2^(f m+1)):ℕ):ℝ) by exact_mod_cast (hDy m hm).2)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
    have hT' := (hT m hm).2.2
    change Real.log m≤l+((f m+1:ℕ):ℝ)*l at H
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (show 0<2*l by positivity)).mpr
    have hV' : 4*l≤V := hV
    push_cast at H
    nlinarith only [H,hT',hV']
  have hCover : (∑ m∈T,w m)≤∑ i∈S,prattEarlyRealDyad σ q (2^(i+1)) := by
    let G (i : ℕ) := T.filter (fun m => f m=i)
    have hCov : S.biUnion G=T := by
      ext m
      simp only [Finset.mem_biUnion,S,Finset.mem_image,G,Finset.mem_filter]
      constructor
      · rintro ⟨i,hi,hm,he⟩
        exact hm
      · intro hm
        exact ⟨f m,⟨m,hm,rfl⟩,hm,rfl⟩
    have hDis : Set.PairwiseDisjoint (↑S) G := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro m hi hj
      exact hij (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2)
    rw [←hCov,Finset.sum_biUnion hDis]
    apply Finset.sum_le_sum
    intro i hi
    unfold prattEarlyRealDyad
    have Hsub : G i⊆(Finset.Ioc (2^(i+1)) (2*2^(i+1))).filter (fun m=>(m*q+1).Prime) := by
      intro m hm
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp hm
      have HD := hDy m ht
      rw [he] at HD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr HD,(hT m ht).2.1⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg Hsub
    intro m hm _
    have hP := (Finset.mem_filter.mp hm).2
    exact div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hP.one_lt))
      (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hq.one_lt))
  apply hCover.trans ((pratt_early_actual_dyad_tail_sum σ hσ q a hq ha S hSa).trans _)
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · apply div_le_div_of_nonneg_right _ hσ.le
    exact Real.rpow_le_rpow_of_nonpos hA0 (Nat.le_ceil _) (by linarith)
  · have hu : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg hl.le _)

#print axioms pratt_early_actual_multiplier_tail
end
end Pratt
