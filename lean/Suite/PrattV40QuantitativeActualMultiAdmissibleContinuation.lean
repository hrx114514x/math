import Suite.PrattV40QuantitativeActualMultiFixedPivot
import Suite.PrattV40QuantitativeMultiContinuation

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- True multiscale continuation on the original light event with
shortened clock and actual high-factor budget. -/
theorem actual_multi_admissible_continuation_gate {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP k b))
    (G : Finset (SmoothHistory L hL k (restrictFKLState hLP b)))
    (F : Finset (P × ℕ)) (S B : Finset ((P × ℕ) × (P × ℕ)))
    (n eta : ℝ) (s : ℕ) (hn : 1 < n) (heta : eta ≤ 1/2)
    (hL_def : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
    (hF : ∀ i ∈ F, n ≤ (i.1.val:ℝ) ∧ i.2 ≤ k)
    (hX : ∀ x ∈ X, SourceMultiContinuationBudget hP k b n eta s x)
    (hG : ∀ u, SourceMultiContinuationBudget hL k (restrictFKLState hLP b) n eta s u → u ∈ G) :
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
  have hh : ∀ i ∈ F, i.1.val ∉ L := by
    intro i hi h
    rw [hL_def] at h
    have ha := (Finset.mem_filter.mp h).2
    have hb := (hF i hi).1
    have hroot : Real.sqrt n < n := by
      by_contra! ht
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ n),
        mul_nonneg (show 0 ≤ Real.sqrt n-n by linarith) (show 0 ≤ Real.sqrt n+n by positivity)]
    linarith
  have hLow : ∀ x ∈ X, ∀ m ∈ smoothHistoryWord hP k b x, ∀ q, q.Prime → q ∣ m → q ∈ L := by
    intro x hx m hm q hq hd
    rw [hL_def]
    have hLight := source_multi_continuation_implies_light hP k b n eta s (by linarith) x (hX x hx)
    exact Finset.mem_filter.mpr ⟨smoothHistoryWord_prime_support hP k b x m hm q hq hd,
      literal_light_continuation_low hP h2 k b x n eta hn heta
        hLight.1 hLight.2 m hm q hq hd⟩
  have hTime (x) (_ : x ∈ X) (i) (hi : i ∈ F) :
      i.2 ≤ (smoothHistoryWord hP k b x).length := by
    rw [smoothHistoryWord_length]
    exact (hF i hi).2
  have hG' (x) (hx : x ∈ X) (t : SmoothHistory L hL k (restrictFKLState hLP b))
      (hw : smoothHistoryWord hL k (restrictFKLState hLP b) t = smoothHistoryWord hP k b x)
      (_ : smoothHistoryStates hL k (restrictFKLState hLP b) t =
        (smoothHistoryStates hP k b x).map (restrictFKLState hLP)) : t ∈ G := by
    apply hG
    unfold SourceMultiContinuationBudget
    rw [hw]
    exact hX x hx
  exact actual_multi_fixed_pivot_gate hLP hP hL k b X G F S B hh hLow hTime hG'
    hlo hhi hSingle hGood hSame hBad

#print axioms actual_multi_admissible_continuation_gate
end
end QuantitativePratt
