import Suite.PrattV40QuantitativeLiteralWordAdmissibility
import Suite.PrattV40QuantitativeShiftedOldWordCount
import Suite.PrattV40QuantitativeCheapPathMostAdmissible

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Exact source deterministic reduction, no probabilistic assumptions:
a new cheap but nonexceptional old word has few nonadmissible blocks. -/
theorem source_word_new_cheap_most_admissible
    (w : List ℕ) (n μ eta A ρ θ : ℝ) (hμ : 0 < μ) (hη : 0 < eta) (hρ : 0 ≤ ρ) :
    let k := ⌈μ⌉₊
    let N := sourceMultiPrefixLength n μ
    let K := N (k-1)
    let v := Real.log n
    let s := ⌈10*v/μ⌉₊
    let J := ⌊v/μ⌋₊
    let b := K+s+J
    let B := n^5
    let W := Finset.range (w.length-b+1)
    let scale := fun j : ℕ => (1000:ℝ)^j*n
    let base := Real.sqrt v
    0 < v → 2*A ≤ Real.log base → A ≤ B →
    b ≤ w.length →
    (∀ j < k, N j ≤ K ∧ 0 < scale j ∧ eta*scale j/2 < B-A ∧
      4*scale j ≤ μ*N j ∧ (N j:ℝ)*A+eta*scale j/2 ≤ (scale j)^2 ∧ μ*(N j:ℝ) ≤ 5*scale j) →
    (eta*v/2 < B-A ∧ 10*v ≤ μ*s ∧ ((s+J:ℕ):ℝ)*A+eta*v/2 ≤ v^2 ∧
      μ*((s+J:ℕ):ℝ) ≤ 12*v) →
    μ*w.length ≤ sourceCappedWordCost A w →
    sourceCappedWordCost B w ≤ (1+ρ)*μ*w.length →
    (∀ l ∈ insert s ((Finset.range k).image N),
      (((Finset.range (w.length-l+1)).filter (fun a =>
        sourceCappedWordCost A ((w.drop a).take l) ≤ μ*l)).card:ℝ) ≤ θ*w.length) →
    ((W.filter (fun a => ¬sourceMultiWordAdmissible n μ eta
      ((w.drop a).take b))).card:ℝ) ≤ (3*θ+72*ρ/eta)*w.length := by
  intro k N K v s J b B W scale base hv hbase hAB hb hg hc hOld hNew hd
  let m := fun i : ℕ => w[i]?.getD 1
  let G := Finset.range k
  have hG : G.Nonempty := by
    refine ⟨0,Finset.mem_range.mpr ?_⟩
    have hp : μ ≤ (k:ℝ) := Nat.le_ceil _
    by_contra! he
    have hzero : k = 0 := by omega
    rw [hzero,Nat.cast_zero] at hp
    linarith
  have hW (a) (ha : a ∈ W) : a+K+(s+J) ≤ w.length := by
    have H := Finset.mem_range.mp ha
    dsimp only [b] at hb H
    omega
  have hOld' := hOld
  have hNew' := hNew
  rw [sourceCappedWordCost_eq_index_sum] at hOld' hNew'
  have hDef (j) (hj : j ∈ G) :
      (((W.filter (fun a =>
        (∑ i ∈ Finset.Ico (a+(K-N j)) (a+(K-N j)+N j),min (Real.log (m i:ℝ)) A) ≤ μ*N j)).card:ℝ))
        ≤ θ*w.length := by
    have H := source_shifted_old_deficiency_count w W (K-N j) (N j) A μ
      (fun a ha => by have H := hW a ha; have Hn := (hg j (Finset.mem_range.mp hj)).1; omega)
    exact H.trans (hd (N j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))
  have hDefC : (((W.filter (fun a =>
        (∑ i ∈ Finset.Ico (a+K) (a+K+s),min (Real.log (m i:ℝ)) A) ≤ μ*s)).card:ℝ))
        ≤ θ*w.length := by
    have H := source_shifted_old_deficiency_count w W K s A μ (fun a ha => by have H := hW a ha; omega)
    exact H.trans (hd s (Finset.mem_insert_self _ _))
  have H := cheap_path_has_most_admissible_literal_blocks G W hG m N scale w.length K s J
    base v eta A B μ ρ θ (Real.sqrt_pos.2 hv) hbase hAB hη hv hρ hW
    hOld' hNew' (fun j hj => hg j (Finset.mem_range.mp hj)) hDef hc hDefC
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) H
  intro a ha
  obtain ⟨haW,hn⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨haW,?_⟩
  dsimp only
  by_contra! hp
  apply hn
  refine source_word_good_windows_force_admissible w a n μ eta ?_
    (fun j hj => (hg j hj).1) hp.1 ?_
  · have H := hW a haW
    change a+(K+s+J) ≤ w.length
    omega
  · simpa only [G,Finset.card_range] using hp.2

#print axioms source_word_new_cheap_most_admissible
end
end QuantitativePratt
