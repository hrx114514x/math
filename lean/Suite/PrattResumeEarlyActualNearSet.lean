import Suite.PrattResumeEarlyNearGridBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Transfer the near/middle budget to an arbitrary set of actual long-link multipliers. -/
theorem pratt_early_actual_near_set (σ : ℝ) (hσ : 0<σ)
    (q : ℕ) (hq : q.Prime) (L x Y τ C : ℝ)
    (hL : 0<L) (hU : 1≤Real.log L) (hxU : 2*Real.log L≤x)
    (hx : 4*Real.log 2≤x) (hY0 : 0≤Y) (hY : Y≤2*L) (hτ : 0≤τ) (hC : 0≤C)
    (T : Finset ℕ) (hT : ∀ m∈T,3≤m∧(m*q+1).Prime∧x+Real.log 2≤Real.log m∧Real.log m≤Y)
    (hRate : ∀ i : ℕ,
      let M : ℕ := 2^(i+1)
      let v := Real.log (M:ℝ)
      x≤v→v≤Y→
      (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
        ((1+(τ*L/Real.log L)/v)/L+1/(v*(1+Real.log (v/Real.log L))^2))) :
    (∑ m∈T,prattEarlyWeightRatio σ q (m*q+1))≤C*
      (Y/(Real.log 2*L)+5*τ/Real.log 2+
        largeLinkLogPotential (Real.log L) (x/2)/Real.log 2) := by
  classical
  let f (m : ℕ) := (m-1).log2-1
  let S := T.image f
  let w (m : ℕ) := prattEarlyWeightRatio σ q (m*q+1)
  let l := Real.log 2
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
  have hLog (i : ℕ) : Real.log (((2:ℕ)^(i+1):ℕ):ℝ)=((i+1:ℕ):ℝ)*l := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hS (i : ℕ) (hi : i∈S) : x≤((i+1:ℕ):ℝ)*l ∧ ((i+1:ℕ):ℝ)*l≤Y := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have hM0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (hT m hm).1; omega)
    have H := Real.log_le_log hM0 (show (m:ℝ)≤((2*(2^(f m+1)):ℕ):ℝ) by exact_mod_cast (hDy m hm).2)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),hLog] at H
    have hBT := hT m hm
    constructor
    · dsimp [l] at *
      linarith [hBT.2.2.1]
    · rw [← hLog]
      exact (Real.log_le_log (by positivity) (by exact_mod_cast (hDy m hm).1.le)).trans hBT.2.2.2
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
  apply hCover.trans
  apply pratt_early_near_grid_budget σ hσ q hq L x Y τ C hL hU hxU hx hY0 hY hτ hC S hS
  intro i hi
  apply hRate i
  · rw [hLog]; exact (hS i hi).1
  · rw [hLog]; exact (hS i hi).2

#print axioms pratt_early_actual_near_set
end
end Pratt
