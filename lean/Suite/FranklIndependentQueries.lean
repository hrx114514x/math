import Suite.FranklSingleBoxExact

namespace FranklIndependentQueries
open Finset FranklThreshold
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def maximalVisibility (Q : Finset (I → ℕ)) (m : I → ℕ) (i : I) (k : ℕ) : ℝ :=
  if h : (Q.filter (fun e => e i = k)).Nonempty then
    (Q.filter (fun e => e i = k)).sup' h (visibility m i)
  else 0

def harmonicScore (Q : Finset (I → ℕ)) (m : I → ℕ) : ℝ :=
  ∑ i, ∑ k ∈ Ico 1 (m i),
    Real.log (((k : ℝ)+1)/k) * maximalVisibility Q m i k

def hasPrivateMinimum (Q : Finset (I → ℕ)) (m : I → ℕ) : Prop :=
  ∀ e ∈ Q, ∃ i, e i < m i ∧ ∀ f ∈ Q, f ≠ e → e i < f i

theorem answers_powerset (Q X : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e)
    (hX : ∀ x, x ∈ X ↔ admissible m x) (hprivate : hasPrivateMinimum Q m) :
    X.image (answers Q) = Q.powerset := by
  ext S
  rw [mem_image, mem_powerset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact filter_subset _ _
  · intro hS
    refine ⟨meet m S, (hX _).mpr (meet_mem_grid hm hQ hS), ?_⟩
    ext e
    simp only [answers, mem_filter]
    constructor
    · rintro ⟨he,hle⟩
      by_contra heS
      obtain ⟨i,hi,hp⟩ := hprivate e he
      have he' : e i + 1 ≤ meet m S i := by
        apply (Finset.le_inf'_iff _ _).mpr
        intro f hf
        rcases mem_insert.mp hf with h | hf
        · subst f
          omega
        · have hx := hp f (hS hf) (fun h => heS (h ▸ hf))
          omega
      exact (Nat.not_succ_le_self _) (he'.trans (hle i))
    · intro he
      exact ⟨hS he, fun i => Finset.inf'_le _ (mem_insert_of_mem he)⟩

theorem maximalVisibility_le_sum (Q : Finset (I → ℕ)) (m : I → ℕ) (i : I) (k : ℕ) :
    maximalVisibility Q m i k ≤ ∑ e ∈ Q.filter (fun e => e i = k), visibility m i e := by
  unfold maximalVisibility
  split_ifs with h
  · obtain ⟨e,he,hv⟩ := exists_mem_eq_sup' h (visibility m i)
    rw [hv]
    exact Finset.single_le_sum (fun f hf => by unfold visibility; positivity) he
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem harmonicScore_le_log2_mul (Q X : Finset (I → ℕ)) (m : I → ℕ)
    (hQ : ∀ e ∈ Q, admissible m e)
    (hX : ∀ x, x ∈ X ↔ admissible m x) :
    harmonicScore Q m ≤ (Q.card : ℝ) * Real.log 2 := by
  unfold harmonicScore
  calc
    _ ≤ ∑ i, ∑ k ∈ Ico 1 (m i), ∑ e ∈ Q.filter (fun e => e i = k),
          Real.log (((k : ℝ)+1)/k) * visibility m i e := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro k hk
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (maximalVisibility_le_sum Q m i k)
      apply Real.log_nonneg
      have hp : (0 : ℝ) < k := by exact_mod_cast (mem_Ico.mp hk).1
      exact (le_div_iff₀ hp).mpr (by linarith)
    _ = ∑ i, ∑ e ∈ Q,
          if e i < m i then Real.log ((((e i : ℕ) : ℝ)+1)/(e i)) * visibility m i e else 0 := by
      apply sum_congr rfl
      intro i hi
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro e he
      rw [Finset.sum_ite_eq]
      simp only [mem_Ico, (hQ e he i).1, true_and]
    _ = ∑ e ∈ Q, ∑ i ∈ univ.filter (fun i => e i < m i),
          Real.log ((((e i : ℕ) : ℝ)+1)/(e i)) * visibility m i e := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ e ∈ Q, Real.log 2 := by
      apply sum_le_sum
      intro e he
      have h := FranklSingleBox.single_query_harmonic X m e (hQ e he) hX
      rw [FranklSingleBox.one_query_profiles X m e (hQ e he) hX] at h
      by_cases hex : e = m
      · subst e
        simpa using (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      · simpa [if_neg hex] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem independent_query_harmonic (Q X : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e)
    (hX : ∀ x, x ∈ X ↔ admissible m x) (hprivate : hasPrivateMinimum Q m) :
    harmonicScore Q m ≤ Real.log ((X.image (answers Q)).card : ℝ) := by
  rw [answers_powerset Q X m hm hQ hX hprivate, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow]
  exact harmonicScore_le_log2_mul Q X m hQ hX

theorem incomparable_pair_private (m e f : I → ℕ) (he : admissible m e)
    (hf : admissible m f) (hef : ¬ e ≤ f) (hfe : ¬ f ≤ e) :
    hasPrivateMinimum {e,f} m := by
  intro g hg
  have hlt (a b : I → ℕ) (h : ¬ b ≤ a) : ∃ i, a i < b i := by
    by_contra h'
    push_neg at h'
    exact h h'
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with hh | hh <;> subst g
  · obtain ⟨i,hi⟩ := hlt e f hfe
    refine ⟨i,hi.trans_le (hf i).2,?_⟩
    intro g hg hn
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with h | rfl
    · exact (hn h).elim
    · exact hi
  · obtain ⟨i,hi⟩ := hlt f e hef
    refine ⟨i,hi.trans_le (he i).2,?_⟩
    intro g hg hn
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | h
    · exact hi
    · exact (hn h).elim

theorem incomparable_pair_harmonic (X : Finset (I → ℕ)) (m e f : I → ℕ)
    (he : admissible m e) (hf : admissible m f)
    (hX : ∀ x, x ∈ X ↔ admissible m x) (hef : ¬ e ≤ f) (hfe : ¬ f ≤ e) :
    harmonicScore ({e,f} : Finset (I → ℕ)) m ≤
      Real.log ((X.image (answers {e,f})).card : ℝ) := by
  apply independent_query_harmonic _ X m (fun i => (he i).1.trans (he i).2) _ hX
    (incomparable_pair_private m e f he hf hef hfe)
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with hh | hh <;> subst g
  · exact he
  · exact hf
end
end FranklIndependentQueries

#print axioms FranklIndependentQueries.independent_query_harmonic
#print axioms FranklIndependentQueries.incomparable_pair_harmonic
