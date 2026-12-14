import Suite.PrattResumeEarlyUnrestrictedBoundedReciprocal
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual absolute row on *every* prime q, even with the long filter
removed. The logarithm here is log of log q. -/
theorem pratt_early_unrestricted_row (σ : ℝ) (hσ : 0<σ)
    (q : ℕ) (hq : q.Prime) (T : Finset ℕ) (hT : ∀ m∈T,(m*q+1).Prime) :
    (∑ m∈T,prattEarlyWeightRatio σ q (m*q+1))≤
      2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (8/Real.log 2)+Real.log (2+Real.log q))+
      (250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2) := by
  classical
  let u := Real.log (q:ℝ)
  let l := Real.log 2
  let C := 250000*Real.exp 2
  let w (m : ℕ) := prattEarlyWeightRatio σ q (m*q+1)
  let A := T.filter (fun m=>m<3)
  let B := T.filter (fun m=>3≤m)
  let M := B.filter (fun m : ℕ=>Real.log (m:ℝ)≤8*u)
  let F := B.filter (fun m : ℕ=>8*u<Real.log (m:ℝ))
  have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)<q := by linarith
  have hu : 0<u := Real.log_pos hq1
  have hl : 0<l := Real.log_pos (by norm_num)
  have hC : 0<C := by positivity
  have hA (m : ℕ) (hm : m∈A) : 1≤m ∧ m≤2 := by
    have ⟨hmT,hmA⟩ := Finset.mem_filter.mp hm
    have hmp := hT m hmT
    have hm1 : m≠0 := by intro H; subst m; exact Nat.not_prime_one (by simpa using hmp)
    exact ⟨Nat.pos_of_ne_zero hm1,Nat.le_of_lt_succ hmA⟩
  have hAR (m : ℕ) (hm : m∈A) : w m≤1 := by
    let r := m*q+1
    have hqr : (q:ℝ)≤r := by
      have HH : q≤r := by
        simpa only [one_mul] using ((Nat.mul_le_mul_right q (hA m hm).1).trans (Nat.le_add_right (m*q) 1))
      exact_mod_cast HH
    have hR := Real.log_le_log hq0 hqr
    have hp := hT m (Finset.mem_filter.mp hm).1
    have hqD : (q:ℝ)*u^σ≤(r:ℝ)*Real.log r^σ :=
      mul_le_mul hqr (Real.rpow_le_rpow hu.le hR hσ.le) (Real.rpow_nonneg hu.le _) (by positivity)
    change prattEarlyWeightRatio σ q r≤1
    unfold prattEarlyWeightRatio prattEarlyRowWeight
    apply (div_le_one (by positivity : 0<1/((q:ℝ)*Real.log q^σ))).mpr
    exact one_div_le_one_div_of_le (by positivity) hqD
  have hAs : (∑ m∈A,w m)≤2 := by
    have hSub : A⊆Finset.Icc 1 2 := fun m hm=>Finset.mem_Icc.mpr (hA m hm)
    have hCard : A.card≤2 := (Finset.card_le_card hSub).trans_eq (by decide)
    exact (Finset.sum_le_sum hAR).trans (by simpa using (show (A.card:ℝ)≤2 by exact_mod_cast hCard))
  have hMs : (∑ m∈M,w m)≤C/l*(1+Real.log (8/l)+Real.log (2+u)) := by
    have H := pratt_early_unrestricted_bounded_reciprocal σ hσ q hq (8*u) (by positivity) M
      (fun m hm=>by
        obtain ⟨hB,hM⟩ := Finset.mem_filter.mp hm
        obtain ⟨h',hlow⟩ := Finset.mem_filter.mp hB
        exact ⟨hlow,hT m h',hM⟩)
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_assoc,add_le_add_iff_left,← Real.log_mul (by positivity : 8/l≠0)
      (by positivity : 2+u≠0)]
    apply Real.log_le_log ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _))
    apply max_le
    · have hl8 : l≤8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have H₁ : 1≤8/l := (le_div_iff₀ hl).mpr (by simpa using hl8)
      have H₂ : 1≤2+u := by linarith
      simpa using mul_le_mul H₁ H₂ (by norm_num : (0:ℝ)≤1) (by positivity : 0≤8/l)
    · rw [show 8*u/l=(8/l)*u by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFs : (∑ m∈F,w m)≤C*(1/2:ℝ)^σ/(σ*l) := by
    have H := pratt_early_actual_far_tail σ 8 hσ (by norm_num) q hq F (fun m hm=>by
      obtain ⟨hB,hF⟩ := Finset.mem_filter.mp hm
      obtain ⟨h',hlow⟩ := Finset.mem_filter.mp hB
      refine ⟨hT m h',?_⟩
      have hmp : (0:ℝ)<m := by exact_mod_cast (show 0<m from (by decide : 0<3).trans_le hlow)
      have hh : Real.log ((q:ℝ)^(8:ℝ))<Real.log (m:ℝ) := by rwa [Real.log_rpow hq0]
      have hqm := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 _) hmp).mp hh
      have hMr : (m:ℝ)≤((m*q+1:ℕ):ℝ) := by
        push_cast
        nlinarith only [mul_nonneg hmp.le (sub_nonneg.mpr hq1.le)]
      exact hqm.trans_le hMr)
    norm_num at H
    exact H
  have hSplitA : (∑ m∈A,w m)+(∑ m∈B,w m)=∑ m∈T,w m := by
    unfold A B
    simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not (s:=T) (p:=fun m=>m<3) w)
  have hSplitF : (∑ m∈M,w m)+(∑ m∈F,w m)=∑ m∈B,w m := by
    unfold M F
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not (s:=B) (p:=fun m : ℕ=>Real.log (m:ℝ)≤8*u) w)
  change (∑ m∈T,w m)≤2+C/l*(1+Real.log (8/l)+Real.log (2+u))+C*(1/2:ℝ)^σ/(σ*l)
  linarith only [hAs,hMs,hFs,hSplitA,hSplitF]

#print axioms pratt_early_unrestricted_row

/-- The unconditional all-prime reciprocal row is genuinely summable;
a fortiori the same bound applies to its long-link subcollection. -/
theorem pratt_early_unrestricted_row_tsum (σ : ℝ) (hσ : 0<σ) (q : ℕ) (hq : q.Prime) :
    let F := fun m : ℕ => if (m*q+1).Prime then prattEarlyWeightRatio σ q (m*q+1) else 0
    Summable F ∧ (∑' m : ℕ,F m)≤
      2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (8/Real.log 2)+Real.log (2+Real.log q))+
      (250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2) := by
  classical
  let F := fun m : ℕ => if (m*q+1).Prime then prattEarlyWeightRatio σ q (m*q+1) else 0
  let C := 2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (8/Real.log 2)+Real.log (2+Real.log q))+
      (250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2)
  change Summable F ∧ (∑' m : ℕ,F m)≤C
  have h0 (m : ℕ) : 0≤F m := by
    unfold F
    split_ifs with hp
    · exact div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hp.one_lt))
        (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hq.one_lt))
    · rfl
  have hB (N : ℕ) : (∑ m∈Finset.range N,F m)≤C := by
    unfold F
    rw [← Finset.sum_filter]
    exact pratt_early_unrestricted_row σ hσ q hq _ (fun m hm=>(Finset.mem_filter.mp hm).2)
  have hS := summable_of_sum_range_le h0 hB
  exact ⟨hS,hS.tsum_le_of_sum_range_le hB⟩

#print axioms pratt_early_unrestricted_row_tsum
end
end Pratt
