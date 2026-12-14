import Suite.PrattV40QuantitativeLiteralAdmissibleSlices

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem source_word_good_windows_force_admissible (w : List ℕ) (a : ℕ)
    (n μ eta : ℝ) :
    let k := ⌈μ⌉₊
    let K := sourceMultiPrefixLength n μ (k-1)
    let N := sourceMultiPrefixLength n μ
    let s := ⌈10*Real.log n/μ⌉₊
    let J := ⌊Real.log n/μ⌋₊
    let m := fun i => w[i]?.getD 1
    let base := Real.sqrt (Real.log n)
    a+(K+s+J) ≤ w.length →
    (∀ i < k,N i ≤ K) →
    testWindowContinuationGood m (a+K) s J base (Real.log n) eta →
    (((Finset.range k).filter (fun i => ¬testWindowPrefixGood m
       (a+(K-N i)) (N i) base ((1000:ℝ)^i*n) eta)).card:ℝ) < (k:ℝ)/2 →
    sourceMultiWordAdmissible n μ eta ((w.drop a).take (K+s+J)) := by
  intro k K N s J m base hfit hN hc hp
  let U := Finset.range k
  let v := (w.drop a).take (K+s+J)
  let good (i : ℕ) := testWindowPrefixGood m (a+(K-N i)) (N i) base ((1000:ℝ)^i*n) eta
  have hlen : v.length = K+s+J := by
    dsimp [v]
    rw [List.length_take,List.length_drop,min_eq_left]
    omega
  have he : U.filter (fun i =>
      sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta ((v.take K).drop (K-N i))) =
        U.filter good := by
    ext i
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hi => ?_)
    have hn := hN i (Finset.mem_range.mp hi)
    have hw := (source_word_multiblock_subwords w a K s J (N i) hn).1
    change ((v.take K).drop (K-N i)) = _ at hw
    rw [hw]
    exact source_word_prefix_slice_test_iff w (a+(K-N i)) (N i) n ((1000:ℝ)^i*n) eta (by omega)
  have hsum := Finset.filter_card_add_filter_neg_card_eq_card (s:=U) good
  have hsum' : ((U.filter good).card:ℝ) + ((U.filter (fun i => ¬good i)).card:ℝ) = k := by
    exact_mod_cast (show (U.filter good).card + (U.filter (fun i => ¬good i)).card = k from
      hsum.trans (Finset.card_range k))
  have hmaj : (k:ℝ) ≤ 2*((U.filter good).card:ℝ) := by
    change ((U.filter (fun i => ¬good i)).card:ℝ) < (k:ℝ)/2 at hp
    linarith
  refine ⟨hlen,?_,?_⟩
  · change k ≤ 2*(U.filter (fun i =>
      sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta ((v.take K).drop (K-N i)))).card
    rw [he]
    exact_mod_cast hmaj
  · change sourceMultiContinuationWord n eta s (v.drop K)
    have hw := (source_word_multiblock_subwords w a K s J K le_rfl).2
    change v.drop K = _ at hw
    rw [hw]
    exact (source_word_continuation_slice_test_iff w (a+K) s J n eta (by omega)).2 hc

#print axioms source_word_good_windows_force_admissible
end
end QuantitativePratt
