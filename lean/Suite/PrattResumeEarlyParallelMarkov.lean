import Suite.PrattResumeEarlyParallelMomentUpper

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

def prattEarlyIntermediateReciprocal (S : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ m∈prattEarlyParallelGoodMultipliers S q,1/(m:ℝ)

/-- Quantitative Markov accounting via genuinely distinct multiplier
words, avoiding any repeat-position or approximate shape input. -/
theorem pratt_early_distinct_parallel_markov (Q k : ℕ) (S : Finset ℕ) (v d : ℝ)
    (hv : 0<v) (hd : 0≤d) (hdk : (k:ℝ)*d≤v)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hD : 100000*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hS : ∀ m∈S,0<m ∧ (m:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧ 1/(m:ℝ)≤d) :
    let E := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧ 2*v<prattEarlyIntermediateReciprocal S (Q+1+x))
    let D := ((10000*Real.exp 12)*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/Real.log (Q:ℝ)
    (E.card:ℝ)≤2*(Q:ℝ)*D*((D*(∑ m∈S,1/(m:ℝ)))/v)^k := by
  dsimp only
  let E := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧ 2*v<prattEarlyIntermediateReciprocal S (Q+1+x))
  let D := ((10000*Real.exp 12)*((k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/Real.log (Q:ℝ)
  have hL (x : ℕ) (hx : x∈E) : v^k≤prattEarlyParallelRootMoment S (Q+1+x) k := by
    obtain ⟨_,hp,hL⟩ := Finset.mem_filter.mp hx
    unfold prattEarlyParallelRootMoment
    rw [if_pos hp]
    apply pratt_early_distinct_moment_lower k _ _ v d hv.le hd
    · intro m hm
      exact ⟨by positivity,(hS m (Finset.mem_filter.mp hm).1).2.2⟩
    · change v+(k:ℝ)*d≤prattEarlyIntermediateReciprocal S (Q+1+x)
      linarith only [hL,hdk]
  have hP (x : ℕ) : 0 ≤ prattEarlyParallelRootMoment S (Q+1+x) k := by
    unfold prattEarlyParallelRootMoment
    split_ifs
    · exact Finset.sum_nonneg (fun w hw=>pratt_early_distinct_word_weight_nonneg _ _ (fun m _=>by positivity))
    · exact le_rfl
  have hE := Finset.sum_le_sum hL
  rw [Finset.sum_const,nsmul_eq_mul] at hE
  have hSub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : E⊆Finset.range Q)
    (fun x _ _=>hP x)
  have hU := pratt_early_parallel_root_moment_upper Q k S hQ hD (fun m hm=>⟨(hS m hm).1,(hS m hm).2.1⟩)
  have H := (hE.trans hSub).trans hU
  apply ((le_div_iff₀ (pow_pos hv k)).mpr H).trans_eq
  change (2*(Q:ℝ)*D^(k+1)*(∑ m∈S,1/(m:ℝ))^k)/v^k =
    2*(Q:ℝ)*D*((D*(∑ m∈S,1/(m:ℝ)))/v)^k
  rw [div_pow,mul_pow,pow_succ']
  ring

#print axioms pratt_early_distinct_parallel_markov
end
end Pratt
