import Suite.PrattV40QuantitativeLiteralProfile

namespace QuantitativePratt
open scoped BigOperators
open Filter Classical
noncomputable section

theorem sublist_nonnegative_map_sum {α : Type*} (f : α → ℝ)
    {v w : List α} (h : v.Sublist w) (hf : ∀ a ∈ w, 0 ≤ f a) :
    (v.map f).sum ≤ (w.map f).sum := by
  induction h with
  | slnil => simp
  | cons a h ih =>
    exact (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))).trans
      (le_add_of_nonneg_left (hf a (List.mem_cons_self ..)))
  | cons₂ a h ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add_left (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))) _

theorem sourceBandCost_nonneg (n : ℝ) (m : ℕ) : 0 ≤ sourceBandCost n m := by
  apply Finset.sum_nonneg
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h.le))

theorem literal_word_product_profile (P : Finset ℕ) (w : List ℕ)
    (n A B : ℝ) (hA : A ≤ n^2)
    (hpos : ∀ m ∈ w, 0 < m)
    (hsub : ∀ m ∈ w, m.primeFactors ⊆ P)
    (hlog : (w.map (fun m : ℕ => Real.log (m:ℝ))).sum ≤ A)
    (hband : (w.map (sourceBandCost n)).sum ≤ B) :
    let Q := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log n))
    let M := Pratt.wordMultiplier w
    M ≠ 0 ∧ Real.log M ≤ A ∧
      (∑ p ∈ M.primeFactors.filter (fun p => p ∉ Q),
        (M.factorization p:ℝ)*Real.log p) ≤ B := by
  intro Q M
  have hn : M ≠ 0 := (positive_wordMultiplier hpos).ne'
  have hl : Real.log M ≤ A := (log_wordMultiplier_eq_sum hpos).trans_le hlog
  have hM : (M:ℝ) ≤ Real.exp (n^2) := by
    have h := Real.exp_le_exp.mpr (hl.trans hA)
    rwa [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h
  have hpM : M.primeFactors ⊆ P := prime_support_wordMultiplier hsub
  refine ⟨hn,hl,?_⟩
  have he : M.primeFactors.filter (fun p => p ∉ Q) =
      M.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log n) < (p:ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hq⟩
      refine ⟨hp,lt_of_not_ge ?_⟩
      exact fun hle => hq (Finset.mem_filter.mpr ⟨hpM hp,hle⟩)
    · rintro ⟨hp,hq⟩
      exact ⟨hp,fun hh => (not_le_of_gt hq) (Finset.mem_filter.mp hh).2⟩
  rw [he]
  change highPrimeCost (Real.sqrt (Real.log n)) M ≤ B
  rw [← sourceBandCost_eq_high n M hM]
  exact (band_wordMultiplier_eq_sum P n hpos hsub).trans_le hband


/-- Every actual qualifying continuation subproduct obeys the original
n^epsilon cardinality and radical bounds, even when subwords are taken
at different times and from different trajectories. -/
theorem actual_light_continuation_subproduct_profiles (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) k b (F : Finset ℕ),
      (∀ M ∈ F, ∃ (x : SmoothHistory P hP k b) (w : List ℕ),
        SourceLightBudget hP k b n ((Real.log n)^2) (eta*Real.log n) x ∧
        w.Sublist (smoothHistoryWord hP k b x) ∧ M = Pratt.wordMultiplier w) →
      (F.card:ℝ) ≤ Real.exp (eps*Real.log n) ∧
      ∀ M ∈ F, (supportRadical M:ℝ) ≤ Real.exp (eps*Real.log n) := by
  have hp := Real.tendsto_log_atTop.eventually (light_continuation_profile_exponential eta eps heta)
  filter_upwards [eventually_ge_atTop (1:ℝ),hp] with n hn hp
  intro P hP h2 k b F hF
  let Q := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log n))
  have hQ : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ Real.sqrt (Real.log n) := fun p h =>
    ⟨hP p (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  apply hp Q F hQ
  intro M hm
  obtain ⟨x,w,hbudget,hw,rfl⟩ := hF M hm
  have hMin := smoothHistoryWord_all_ge_two hP h2 k b x
  have hpos (m : ℕ) (hm : m ∈ w) : 0 < m := (by norm_num : 0<2).trans_le (hMin m (hw.subset hm))
  have hsub (m : ℕ) (hm : m ∈ w) : m.primeFactors ⊆ P := by
    intro p hp
    have ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact smoothHistoryWord_prime_support hP k b x m (hw.subset hm) p hpr hd
  have hA : (Real.log n)^2 ≤ n^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg hn) _ _
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < n)]
  apply literal_word_product_profile P w n _ _ hA hpos hsub
  · exact (sublist_nonnegative_map_sum (fun m : ℕ => Real.log m) hw (fun m hm =>
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by have := hMin m hm; omega)))).trans hbudget.1
  · exact (sublist_nonnegative_map_sum (sourceBandCost n) hw (fun m _ =>
      sourceBandCost_nonneg n m)).trans hbudget.2

#print axioms actual_light_continuation_subproduct_profiles
end
end QuantitativePratt
