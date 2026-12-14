import Suite.PrattV40QuantitativeActualMultiBadFullPrefix
import Suite.PrattV40QuantitativeActualLiteralMultiBlock
import Suite.PrattV40QuantitativeElementaryDyadCounts

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 500000 in
/-- The literal row gate consumes only genuine dyad cardinal cutoffs
and a surviving continuation gap. It constructs the complete prefix
exception probability itself, uniformly over all initial states. -/
theorem actual_multi_row_from_dyad_bad_sets (eta : ℝ) (hη : 0 < eta) (hEta : 4*eta < 1/30) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (μ : ℝ) (b : Pratt.PrattFKLState P),
      let k := ⌈μ⌉₊
      let G := Finset.range k
      let N := sourceMultiPrefixLength n μ
      let K := N (k-1)
      let s := ⌈10*Real.log n/μ⌉₊
      let m := s + ⌊Real.log n/μ⌋₊
      let scale := fun i : ℕ => 1000^i*n
      let T := fun i => if i < k then Pratt.prattSparsePrimeDyad (scale i) else ∅
      k ≤ n → (∀ i ∈ G,N i ≤ K) →
      ∀ (hT : ∀ i,T i ⊆ P) (D : ℕ → Finset (ℕ → ℕ)),
      (∀ i ∈ G,(D i).card ≤ ((∏ p ∈ T i,p:ℕ):ℝ)*Real.exp (-((scale i:ℕ):ℝ)/30)) →
      (∀ x : SmoothHistory P hP K b,
        k ≤ 2*((Finset.range k).filter (fun i => sourceMultiPrefixWord n ((scale i:ℕ):ℝ) eta
          ((smoothHistoryWord hP K b x).drop (K-N i)))).card →
        (∀ i ∈ G, sourceMultiPrefixWord n ((scale i:ℕ):ℝ) eta
          ((smoothHistoryWord hP K b x).drop (K-N i)) →
          actualTargetVector (T i) (hT i) (smoothHistoryEndpoint hP K b x) ∉ D i) →
        let c := smoothHistoryEndpoint hP K b x
        (∑' t : SmoothHistory P hP m c,
          if SourceMultiContinuationBudget hP m c n eta s t then smoothHistoryWeight hP m c t else 0) ≤
            ENNReal.ofReal (1-1/33554432)) →
      (∑' t : SmoothHistory P hP (m+K) b,
        if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (m+K) b t)
        then smoothHistoryWeight hP (m+K) b t else 0) ≤ ENNReal.ofReal (1-1/67108864) := by
  obtain ⟨n₀,hB⟩ := eventually_atTop.1 (actual_multi_bad_pivot_full_prefix eta hη)
  have hnR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (1:ℕ),
    hnR.eventually (multi_bad_prefix_budget_vanish eta (1/67108864) hEta (by norm_num))]
    with n hn₀ hn hBudget
  intro P hP h2 μ b k G N K s m scale T hk hN hT D hD hG
  let B (i : ℕ) (x : SmoothHistory P hP K b) :=
    sourceMultiPrefixWord n ((scale i:ℕ):ℝ) eta ((smoothHistoryWord hP K b x).drop (K-N i)) ∧
    actualTargetVector (T i) (hT i) (smoothHistoryEndpoint hP K b x) ∈ D i
  let β (i : ℕ) := ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*((scale i:ℕ):ℝ)))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnsc (i : ℕ) : n ≤ scale i := by
    have h : 1 ≤ (1000:ℕ)^i := one_le_pow₀ (by norm_num)
    exact (one_mul n).symm.le.trans (Nat.mul_le_mul_right n h)
  apply actual_literal_multi_block_conditional hP h2 b n μ eta hn0 G B β
  · have hc : (G.card:ℝ) ≤ n := by exact_mod_cast (show G.card ≤ n by simpa [G] using hk)
    have hsc (i : ℕ) : (n:ℝ) ≤ (scale i:ℝ) := by exact_mod_cast hnsc i
    have H := hBudget G (fun i => ((scale i:ℕ):ℝ)) hc (fun i _ => hsc i)
    dsimp only [β]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal H
  · intro i hi
    have H := hB (scale i) (hn₀.trans (hnsc i)) P hP h2 K (N i) b n
      (T i) (hT i) (D i) (hN i hi) hn0 (by exact_mod_cast hnsc i)
      (fun p hp => by
        have hp' : p ∈ Pratt.prattSparsePrimeDyad (scale i) := by
          simpa only [T,if_pos (Finset.mem_range.mp hi)] using hp
        exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hp').1) (hD i hi)
    refine le_trans ?_ H
    apply ENNReal.tsum_le_tsum
    intro t
    by_cases ht : B i t
    · have ht' := ht
      dsimp [B] at ht'
      simp only [if_pos ht,if_pos ht']
      exact le_rfl
    · simp only [if_neg ht]
      exact zero_le _
  · intro x hx hxb
    have hx' : k ≤ 2*((Finset.range k).filter (fun i => sourceMultiPrefixWord n ((scale i:ℕ):ℝ) eta
      ((smoothHistoryWord hP K b x).drop (K-N i)))).card := by
      convert hx using 2
      congr 1
      ext i
      simp only [Finset.mem_filter]
      push_cast [scale]
      rfl
    exact hG x hx' (fun i hi hQ hD => hxb i hi ⟨hQ,hD⟩)

#print axioms actual_multi_row_from_dyad_bad_sets
end
end QuantitativePratt
