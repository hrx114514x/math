import Suite.PrattV40QuantitativeMultiWeightedGate
import Suite.PrattV40QuantitativeVirtualEventMass
import Suite.PrattV40QuantitativeHistoryGateTools

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

set_option maxHeartbeats 700000 in
/-- Actual variable-clock obstruction after selecting the surviving
observations. The source event avoids all tested residues by the real
history coupling. Same-prime and remaining cross-bad pairs are charged
against their actual probabilities, not assumed second moments. -/
theorem actual_multi_fixed_pivot_gate {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP k b))
    (G : Finset (SmoothHistory L hL k (restrictFKLState hLP b)))
    (F : Finset (P × ℕ)) (S B : Finset ((P × ℕ) × (P × ℕ)))
    (hh : ∀ i ∈ F, i.1.val ∉ L)
    (hLow : ∀ x ∈ X, ∀ m ∈ smoothHistoryWord hP k b x, ∀ q, q.Prime → q ∣ m → q ∈ L)
    (hTime : ∀ x ∈ X, ∀ i ∈ F, i.2 ≤ (smoothHistoryWord hP k b x).length)
    (hG : ∀ x ∈ X, ∀ u : SmoothHistory L hL k (restrictFKLState hLP b),
      smoothHistoryWord hL k (restrictFKLState hLP b) u = smoothHistoryWord hP k b x →
      smoothHistoryStates hL k (restrictFKLState hLP b) u =
        (smoothHistoryStates hP k b x).map (restrictFKLState hLP) → u ∈ G) :
    let ρ := fun u => (smoothHistoryWeight hL k (restrictFKLState hLP b) u).toReal
    let z := fun u (i : P × ℕ) =>
      if Pratt.wordOffset ((smoothHistoryWord hL k (restrictFKLState hLP b) u).take i.2)
        ≡ normalizedFKLState b i.1 [MOD i.1.val] then (1:ℝ) else 0
    let u := fun i : P × ℕ => (1:ℝ)/(i.1.val:ℝ)
    let w := ∑ y ∈ G, ρ y
    let a := fun i => ∑ y ∈ G, ρ y * z y i
    let d := fun i j => ∑ y ∈ G, ρ y * z y i * z y j
    (1/96 ≤ ∑ i ∈ F,u i) → (∑ i ∈ F,u i ≤ 6) →
    (∀ i ∈ F, |a i-w*u i| ≤ u i/4) →
    (∀ i ∈ F, ∀ j ∈ F, i ≠ j → (i,j) ∉ S → (i,j) ∉ B →
      |d i j - u j*a i - u i*a j + w*u i*u j| ≤ u i*u j) →
    (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ S then d i j else 0) ≤ 1 →
    (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ B then d i j else 0) ≤ 1 →
    (∑ x ∈ X, smoothHistoryWeight hP k b x) ≤ ENNReal.ofReal (1-1/33554432) := by
  intro ρ z u w a d hlo hhi hSingle hGood hSame hBad
  let A := G.filter (fun y => ∀ i ∈ F, z y i = 0)
  have hAG : A ⊆ G := Finset.filter_subset _ _
  have hg1 : (∑ y ∈ G, ρ y) ≤ 1 := actual_history_weight_real_subprobability hL k _ G
  have hg : (∑ y ∈ A,ρ y) ≤ 1-1/33554432 := by
    apply multi_weighted_obstruction_gate G A F ρ z u S B 1 1
      (fun _ _ => ENNReal.toReal_nonneg)
      (fun y _ i _ => by dsimp [z]; split <;> simp)
      (fun i _ => by dsimp [u]; positivity) hg1 hAG
      (fun y hy => (Finset.mem_filter.mp hy).2) hlo hhi le_rfl le_rfl hSingle hGood
    · refine le_trans ?_ hSame
      apply le_of_eq
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        by_cases h : (i,j) ∈ S <;> simp [h,d]))
    · refine le_trans ?_ hBad
      apply le_of_eq
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        by_cases h : (i,j) ∈ B <;> simp [h,d]))
  have ha := actual_virtual_event_mass_bound hLP hP hL k b X A hLow (by
    intro x hx y hw hs
    apply Finset.mem_filter.mpr
    refine ⟨hG x hx y hw hs,?_⟩
    intro i hi
    dsimp [z]
    rw [hw]
    exact if_neg (actual_history_offset_avoids_start hP k b x i.1 (hh _ hi)
      (hLow x hx) _ (hTime x hx _ hi)))
  refine ha.trans ?_
  have he : (∑ y ∈ A, smoothHistoryWeight hL k (restrictFKLState hLP b) y) =
      ENNReal.ofReal (∑ y ∈ A, ρ y) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.ofReal_toReal]
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  exact he.le.trans (ENNReal.ofReal_le_ofReal hg)

#print axioms actual_multi_fixed_pivot_gate
end
end QuantitativePratt
