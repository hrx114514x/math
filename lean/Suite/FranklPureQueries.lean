import Suite.FranklIndependentQueries
import Suite.FranklOneAxis
import Mathlib.Data.Fintype.BigOperators

namespace FranklPureQueries
open Finset FranklThreshold FranklIndependentQueries
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def thresholds (Q : Finset (I → ℕ)) (m : I → ℕ) (i : I) :=
  (Q.image (fun e => e i)).erase (m i)

def choices (Q : Finset (I → ℕ)) (m : I → ℕ) (i : I) :=
  insert (m i) (thresholds Q m i)

def Pure (Q : Finset (I → ℕ)) (m : I → ℕ) :=
  ∀ e ∈ Q, ∀ i, e i < m i → ∀ j, j ≠ i → e j = m j

theorem choice_admissible (Q : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e)
    (i : I) (k : ℕ) (hk : k ∈ choices Q m i) : 1 ≤ k ∧ k ≤ m i := by
  rcases mem_insert.mp hk with rfl | h
  · exact ⟨hm i,le_rfl⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_of_mem_erase h)
    exact hQ e he i

theorem choice_profile_injective (Q : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e) (hp : Pure Q m) :
    Function.Injective (fun x : (∀ i, ↥(choices Q m i)) => answers Q (fun i => (x i).val)) := by
  intro x y hxy
  have hdir {a b : ∀ i, ↥(choices Q m i)}
      (hab : answers Q (fun i => (a i).val) = answers Q (fun i => (b i).val))
      (i : I) : (b i).val ≤ (a i).val := by
    by_contra! h
    have ha := (a i).property
    have hb := choice_admissible Q m hm hQ i _ (b i).property
    have hai : (a i).val < m i := h.trans_le hb.2
    obtain ⟨e,he,hei⟩ : ∃ e ∈ Q, e i = (a i).val := by
      rcases mem_insert.mp ha with hh | hh
      · exact (ne_of_lt hai hh).elim
      · exact mem_image.mp (mem_of_mem_erase hh)
    have hmem : e ∈ answers Q (fun j => (a j).val) := by
      refine mem_filter.mpr ⟨he,?_⟩
      intro j
      by_cases hj : j=i
      · subst j
        rw [hei]
      · rw [hp e he i (hei ▸ hai) j hj]
        exact (choice_admissible Q m hm hQ j _ (a j).property).2
    rw [hab] at hmem
    have hle := (mem_filter.mp hmem).2 i
    exact (not_le_of_gt h) (by simpa only [hei] using hle)
  funext i
  apply Subtype.ext
  exact le_antisymm (hdir hxy.symm i) (hdir hxy i)

theorem pure_profiles_card (Q X : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e)
    (hX : ∀ x, x ∈ X ↔ admissible m x) (hp : Pure Q m) :
    (X.image (answers Q)).card = ∏ i, ((thresholds Q m i).card+1) := by
  let Y := X.image (answers Q)
  let f : (∀ i, ↥(choices Q m i)) → ↥Y := fun x =>
    ⟨answers Q (fun i => (x i).val), mem_image.mpr
      ⟨_,(hX _).mpr (fun i => choice_admissible Q m hm hQ i _ (x i).property),rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact choice_profile_injective Q m hm hQ hp (congrArg Subtype.val h)
    · intro A
      obtain ⟨x,hx,he⟩ := mem_image.mp A.property
      let u := meet m (answers Q x)
      have hu : ∀ i, u i ∈ choices Q m i := by
        intro i
        by_cases h : u i = m i
        · rw [h]
          exact mem_insert_self ..
        · have hle := (le_meet_iff.mp (show u ≤ meet m (answers Q x) from le_rfl)).1 i
          obtain ⟨q,hq,hqi,_⟩ := meet_threshold_dominated m (filter_subset _ _) (lt_of_le_of_ne hle h)
          exact mem_insert_of_mem (mem_erase.mpr ⟨h,mem_image.mpr ⟨q,hq,hqi⟩⟩)
      refine ⟨fun i => ⟨u i,hu i⟩,Subtype.ext ?_⟩
      exact (answers_meet ((hX _).mp hx) Q).trans he
  have hcard := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_pi, Fintype.card_coe] at hcard
  calc
    (X.image (answers Q)).card = ∏ i, (choices Q m i).card := by
      simpa only [Fintype.card_coe] using hcard.symm
    _ = ∏ i, ((thresholds Q m i).card+1) := by
      apply prod_congr rfl
      intro i hi
      have hni : m i ∉ thresholds Q m i := by simp [thresholds]
      rw [choices,card_insert_of_not_mem hni]

theorem pure_visibility (Q : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e) (hp : Pure Q m)
    (i : I) (k : ℕ) (hk : k < m i) :
    maximalVisibility Q m i k = if k ∈ thresholds Q m i then 1 else 0 := by
  have hpos : (Q.filter fun e => e i = k).Nonempty ↔ k ∈ thresholds Q m i := by
    simp only [thresholds,Finset.Nonempty,mem_filter,mem_erase,mem_image]
    exact ⟨fun h => ⟨ne_of_lt hk,h⟩,And.right⟩
  unfold maximalVisibility
  by_cases h : (Q.filter fun e => e i = k).Nonempty
  · rw [dif_pos h,if_pos (hpos.mp h)]
    have hall : ∀ e ∈ Q.filter (fun e => e i=k), visibility m i e = 1 := by
      intro e he
      obtain ⟨he,hei⟩ := mem_filter.mp he
      unfold visibility
      apply prod_eq_one
      intro j hj
      rw [hp e he i (hei.symm ▸ hk) j (ne_of_mem_erase hj)]
      have hjp : (0:ℝ) < (m j:ℝ) := by exact_mod_cast hm j
      exact div_self hjp.ne'
    obtain ⟨e,he,hh⟩ := exists_mem_eq_sup' h (visibility m i)
    rw [hh,hall e he]
  · rw [dif_neg h,if_neg (fun h' => h (hpos.mpr h'))]

/-- The exact many-query theorem for arbitrary dimensions and lengths
when each query reads at most one axis, even with arbitrarily many tests
on the same axis. The cardinality is the product of all axis counts. -/
theorem pure_query_harmonic (Q X : Finset (I → ℕ)) (m : I → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e)
    (hX : ∀ x, x ∈ X ↔ admissible m x) (hp : Pure Q m) :
    harmonicScore Q m ≤ Real.log ((X.image (answers Q)).card : ℝ) := by
  rw [pure_profiles_card Q X m hm hQ hX hp, Nat.cast_prod, Real.log_prod]
  · unfold harmonicScore
    apply sum_le_sum
    intro i hi
    have hsub : thresholds Q m i ⊆ Ico 1 (m i) := by
      intro k hk
      have hn := ne_of_mem_erase hk
      obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_of_mem_erase hk)
      exact mem_Ico.mpr ⟨(hQ e he i).1, lt_of_le_of_ne (hQ e he i).2 hn⟩
    have heq : (Ico 1 (m i)).filter (fun k => k ∈ thresholds Q m i) = thresholds Q m i := by
      ext k
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
    have hs : (∑ k ∈ Ico 1 (m i), Real.log (((k:ℝ)+1)/k) * maximalVisibility Q m i k) =
        ∑ k ∈ thresholds Q m i, FranklOneAxis.stepWeight k := by
      rw [← heq,Finset.sum_filter]
      apply sum_congr rfl
      intro k hk
      rw [pure_visibility Q m hm hQ hp i k (mem_Ico.mp hk).2]
      by_cases hh : k ∈ thresholds Q m i <;> simp [hh,FranklOneAxis.stepWeight]
    rw [hs]
    exact FranklOneAxis.positive_threshold_harmonic_sum _ (fun k hk => (mem_Ico.mp (hsub hk)).1)
  · intro i hi
    positivity

end
end FranklPureQueries

#print axioms FranklPureQueries.pure_profiles_card
#print axioms FranklPureQueries.pure_query_harmonic
