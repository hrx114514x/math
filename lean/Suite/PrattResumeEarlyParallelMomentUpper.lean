import Suite.PrattResumeEarlyParallelSieve
import Suite.PrattResumeEarlyDistinctMoment

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

def prattEarlyParallelGoodMultipliers (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter (fun m=>(m*q+1).Prime)

def prattEarlyParallelRootMoment (S : Finset ℕ) (q k : ℕ) : ℝ :=
  if q.Prime then prattEarlyDistinctMoment k (prattEarlyParallelGoodMultipliers S q) (fun m=>1/(m:ℝ)) else 0

/-- A genuine high moment of distinct parallel affine roots; the
weight retains the actual product of reciprocal multipliers. -/
theorem pratt_early_parallel_root_moment_upper (Q k : ℕ) (S : Finset ℕ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hD : 100000*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hS : ∀ m∈S,0<m ∧ (m:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) :
    (∑ x∈Finset.range Q,prattEarlyParallelRootMoment S (Q+1+x) k)≤
      2*(Q:ℝ)*(((10000*Real.exp 12)*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(k+1)*(∑ m∈S,1/(m:ℝ))^k := by
  let W := prattEarlyDistinctWords k S
  let B (w : List ℕ) := prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w
  let T (w : List ℕ) (x : ℕ) := (Q+1+x).Prime ∧ ∀ m∈w,(m*(Q+1+x)+1).Prime
  let D := (((10000*Real.exp 12)*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))
  have hW₀ (w : List ℕ) : 0≤B w := pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>by positivity)
  have hD₀ : 0≤D := by
    have H := (pratt_ap_large_Q_log_conditions Q hQ).2.1
    have hQ1 : (1:ℝ)<Q := (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hQ
    have hQlog := Real.log_pos hQ1
    dsimp only [D]
    positivity
  have hSwap (x : ℕ) :
      prattEarlyParallelRootMoment S (Q+1+x) k=(∑ w∈W,if T w x then B w else 0) := by
    unfold prattEarlyParallelRootMoment
    split_ifs with h
    · unfold prattEarlyDistinctMoment
      rw [←Finset.sum_filter]
      have hEq : W.filter (fun w=>T w x)=
          prattEarlyDistinctWords k (prattEarlyParallelGoodMultipliers S (Q+1+x)) := by
        ext w
        rw [Finset.mem_filter]
        unfold W
        rw [pratt_early_distinctWords_mem,pratt_early_distinctWords_mem]
        constructor
        · rintro ⟨⟨hL,hN,hWs⟩,hT⟩
          exact ⟨hL,hN,fun m hm=>Finset.mem_filter.mpr ⟨hWs m hm,hT.2 m hm⟩⟩
        · rintro ⟨hL,hN,hWs⟩
          exact ⟨⟨hL,hN,fun m hm=>(Finset.mem_filter.mp (hWs m hm)).1⟩,
            ⟨h,fun m hm=>(Finset.mem_filter.mp (hWs m hm)).2⟩⟩
      rw [hEq]
    · symm
      apply Finset.sum_eq_zero
      intro w hw
      rw [if_neg (fun H=>h H.1)]
  calc
    _ = ∑ x∈Finset.range Q,∑ w∈W,if T w x then B w else 0 :=
      Finset.sum_congr rfl (fun x _=>hSwap x)
    _ = ∑ w∈W,∑ x∈Finset.range Q,if T w x then B w else 0 := Finset.sum_comm
    _ ≤ ∑ w∈W,(2*(Q:ℝ)*D^(k+1))*B w := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hLen,hN,hW⟩ := (pratt_early_distinctWords_mem k S w).mp hw
      have H := pratt_early_parallel_prime_forms_count Q w hQ (by rwa [hLen]) hN (fun m hm=>hS m (hW m hm))
      rw [hLen] at H
      have hEq : (∑ x∈Finset.range Q,if T w x then B w else 0)=
          (∑ x∈Finset.range Q,if T w x then (1:ℝ) else 0)*B w := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases H : T w x <;> simp [H]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right H (hW₀ w)
    _ = (2*(Q:ℝ)*D^(k+1))*(∑ w∈W,B w) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pratt_early_distinct_moment_upper k S (fun m=>1/(m:ℝ)) (fun m _=>by positivity)) (by positivity)

#print axioms pratt_early_parallel_root_moment_upper
end
end Pratt
