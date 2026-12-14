import Suite.PrattV40QuantitativeSourcePrefixWindowTestCount
import Suite.PrattV40QuantitativeSourceContinuationWindowTestCount
import Suite.PrattV40QuantitativeMultiMajorityWindow

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Deterministic §6 step on the literal windows: a path that is new
cheap but not old deficient has at most the displayed number of
nonadmissible full multiscale block positions. -/
theorem cheap_path_has_most_admissible_literal_blocks
    (G W : Finset ℕ) (hG : G.Nonempty) (m N : ℕ → ℕ) (scale : ℕ → ℝ)
    (h K s J : ℕ) (base v eta A B μ ρ τ : ℝ)
    (hbase : 0 < base) (hL : 2*A ≤ Real.log base) (hAB : A ≤ B)
    (hη : 0 < eta) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hW : ∀ a ∈ W,a+K+(s+J) ≤ h)
    (hOldWhole : μ*(h:ℝ) ≤ ∑ i ∈ Finset.range h,min (Real.log (m i:ℝ)) A)
    (hNewWhole : (∑ i ∈ Finset.range h,min (Real.log (m i:ℝ)) B) ≤ (1+ρ)*μ*h)
    (hGroup : ∀ j ∈ G, N j ≤ K ∧ 0 < scale j ∧
      eta*scale j/2 < B-A ∧ 4*scale j ≤ μ*N j ∧ (N j:ℝ)*A+eta*scale j/2 ≤ (scale j)^2 ∧
      μ*(N j:ℝ) ≤ 5*scale j)
    (hDef : ∀ j ∈ G, (((W.filter (fun a =>
      (∑ i ∈ Finset.Ico (a+(K-N j)) (a+(K-N j)+N j),min (Real.log (m i:ℝ)) A) ≤ μ*N j)).card:ℝ)) ≤ τ*h)
    (hCont : eta*v/2 < B-A ∧ 10*v ≤ μ*s ∧ ((s+J:ℕ):ℝ)*A+eta*v/2 ≤ v^2 ∧ μ*((s+J:ℕ):ℝ) ≤ 12*v)
    (hDefC : (((W.filter (fun a =>
      (∑ i ∈ Finset.Ico (a+K) (a+K+s),min (Real.log (m i:ℝ)) A) ≤ μ*s)).card:ℝ)) ≤ τ*h) :
    let Failed := fun j a => ¬testWindowPrefixGood m (a+(K-N j)) (N j) base (scale j) eta
    let NoCont := fun a => ¬testWindowContinuationGood m (a+K) s J base v eta
    ((W.filter (fun a => NoCont a ∨ (G.card:ℝ)/2 ≤
      ((G.filter (fun j => Failed j a)).card:ℝ))).card:ℝ) ≤
      (3*τ+72*ρ/eta)*h := by
  intro Failed NoCont
  have hBudget : (∑ i ∈ Finset.range h,
      (min (Real.log (m i:ℝ)) B-min (Real.log (m i:ℝ)) A)) ≤ ρ*μ*h := by
    have h := literal_total_excess_bound (Finset.range h) (fun i => Real.log (m i:ℝ)) A B μ ρ
    simpa only [Finset.card_range] using h (by simpa only [Finset.card_range] using hOldWhole)
      (by simpa only [Finset.card_range] using hNewWhole)
  have hEach (j : ℕ) (hj : j ∈ G) : (((W.filter (Failed j)).card:ℝ)) ≤ τ*h+24*ρ*h/eta := by
    obtain ⟨hNK,hpos,hEt,hLo,hUp,hLen⟩ := hGroup j hj
    have H := source_prefix_window_test_count_exact m W h (N j) (K-N j) base (scale j) eta A B μ ρ τ
      hbase hL hAB hη hpos hρ hEt hLo hUp hLen (fun a ha => by have := hW a ha; omega)
      (hDef j hj) hBudget
    apply H.trans
    have hρ' : 0 ≤ ρ*h/eta := by positivity
    calc
      _ = τ*h+10*(ρ*h/eta) := by ring
      _ ≤ τ*h+24*(ρ*h/eta) :=
        add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num) hρ') _
      _ = _ := by ring
  have hC := source_continuation_window_test_count_exact m W h s J K base v eta A B μ ρ τ
    hbase hL hAB hη hv hρ hCont.1 hCont.2.1 hCont.2.2.1 hCont.2.2.2 hW hDefC hBudget
  have H := multi_majority_window_failure_count G W hG Failed NoCont (τ*h+24*ρ*h/eta)
    (by
      intro i hi
      convert hEach i hi using 2
      congr 1
      ext a
      simp only [Finset.mem_filter])
    (by
      convert hC using 2
      congr 1
      ext a
      simp only [Finset.mem_filter,NoCont])
  have hFinal := H.trans_eq (by ring : 3*(τ*(h:ℝ)+24*ρ*h/eta) = (3*τ+72*ρ/eta)*h)
  convert hFinal using 2
  congr 1
  ext a
  simp only [Finset.mem_filter]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  apply iff_of_eq
  congr 3
  ext j
  simp only [Finset.mem_filter]

#print axioms cheap_path_has_most_admissible_literal_blocks
end
end QuantitativePratt

