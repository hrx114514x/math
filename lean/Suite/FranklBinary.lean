import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FranklBinary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def profile (H : Finset V) (E : V → Finset V) (X : Finset V) : Finset V :=
  H.filter (fun i => E i ⊆ X)

def profiles (S H : Finset V) (E : V → Finset V) : Finset (Finset V) :=
  S.powerset.image (profile H E)

noncomputable def weight (A : Finset V) : ℝ := 2 * ((1:ℝ)/2) ^ A.card

noncomputable def total (H : Finset V) (E : V → Finset V) : ℝ := ∑ i ∈ H, weight (E i)

noncomputable def growth (x : ℝ) : ℝ := Real.exp (Real.log 2 * x)

theorem contracting_increases {A B : Finset V} :
    weight A ≤ weight (A \ B) := by
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (a := (1:ℝ)/2) (by norm_num) (by norm_num) (card_le_card sdiff_subset)

theorem contraction_doubles {A B : Finset V} {v : V} (hv : v ∈ A) (hw : v ∈ B) :
    2 * weight A ≤ weight (A \ B) := by
  have h : (A \ B).card + 1 ≤ A.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he =>
      (mem_sdiff.mp (he.symm ▸ hv)).2 hw⟩
  have hp : ((1:ℝ)/2)^A.card ≤ ((1:ℝ)/2)^((A \ B).card+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [pow_succ] at hp
  unfold weight
  linarith

theorem shortest_loss_bound (r : ℕ) (hr : 0 < r) :
    (r : ℝ) * (2 * ((1:ℝ)/2)^r) ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ihh := ih (by omega)
    push_cast at ihh ⊢
    rw [pow_succ]
    change ((n : ℝ)+1) * (2 * ((1:ℝ)/2)^(n+1)) ≤ 1 at ihh
    have hp : 0 ≤ ((1:ℝ)/2)^(n+1) := by positivity
    have hc : (n : ℝ) * ((1:ℝ)/2)^ (n+1) ≥ 0 := by positivity
    nlinarith

theorem branch_card (S H : Finset V) (E : V → Finset V) {j v : V}
    (hj : j ∈ H) (hv : v ∈ E j) (hS : E j ⊆ S) :
    (profiles (S.erase v) (H.filter (fun i => v ∉ E i)) E).card +
      (profiles (S \ E j) (H.filter (fun i => i ∉ E j)) (fun i => E i \ E j)).card
      ≤ (profiles S H E).card := by
  let P := profiles S H E
  let P₀ := P.filter (fun A => j ∉ A)
  let P₁ := P.filter (fun A => j ∈ A)
  let H₀ := H.filter (fun i => v ∉ E i)
  let H₁ := H.filter (fun i => i ∉ E j)
  have h₀ : profiles (S.erase v) H₀ E ⊆ P₀.image (fun A => A ∩ H₀) := by
    intro G hG
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hG
    have hXs := mem_powerset.mp hX
    have hxS : X ⊆ S := hXs.trans (erase_subset ..)
    refine mem_image.mpr ⟨profile H E X, ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_image.mpr ⟨X, mem_powerset.mpr hxS,rfl⟩, ?_⟩
      intro h
      have ht := hXs ((mem_filter.mp h).2 hv)
      exact (not_mem_erase v S) ht
    · ext i
      simp [profile, H₀]
      tauto
  have h₁ : profiles (S \ E j) H₁ (fun i => E i \ E j) ⊆
      P₁.image (fun A => A ∩ H₁) := by
    intro G hG
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hG
    have hxS : X ⊆ S := (mem_powerset.mp hX).trans sdiff_subset
    refine mem_image.mpr ⟨profile H E (X ∪ E j), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_powerset.mpr (union_subset hxS hS),rfl⟩,
        mem_filter.mpr ⟨hj, subset_union_right⟩⟩
    · ext i
      have hs : E i ⊆ X ∪ E j ↔ E i \ E j ⊆ X := by
        constructor
        · intro h a ha
          exact (mem_union.mp (h (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2
        · intro h a ha
          by_cases hab : a ∈ E j
          · exact mem_union_right _ hab
          · exact mem_union_left _ (h (mem_sdiff.mpr ⟨ha,hab⟩))
      simp [profile, H₁, hs]
      tauto
  have hc₀ := (card_le_card h₀).trans card_image_le
  have hc₁ := (card_le_card h₁).trans card_image_le
  have hc : P₀.card + P₁.card = P.card := by
    dsimp [P₀,P₁]
    rw [add_comm]
    exact filter_card_add_filter_neg_card_eq_card _
  exact (Nat.add_le_add hc₀ hc₁).trans_eq hc

theorem branch_weight (H : Finset V) (E : V → Finset V) {j v : V}
    (hv : v ∈ E j) (hshort : ∀ i ∈ H, (E j).card ≤ (E i).card) :
    2 * total H E - 2 ≤
    total (H.filter (fun i => v ∉ E i)) E +
      total (H.filter (fun i => i ∉ E j)) (fun i => E i \ E j) := by
  let W := H.filter (fun i => i ∈ E j)
  have hW : total W E ≤ 1 := by
    have hc : W.card ≤ (E j).card := card_le_card (fun i hi => (mem_filter.mp hi).2)
    have hr : 0 < (E j).card := card_pos.mpr ⟨v,hv⟩
    calc
      total W E ≤ ∑ _ ∈ W, weight (E j) := by
        apply sum_le_sum
        intro i hi
        unfold weight
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one (a := (1:ℝ)/2) (by norm_num) (by norm_num) (hshort i (mem_filter.mp hi).1)
      _ = (W.card : ℝ) * weight (E j) := by simp
      _ ≤ ((E j).card : ℝ) * weight (E j) := by
        apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
        exact_mod_cast hc
      _ ≤ 1 := shortest_loss_bound _ hr
  have hc : 2 * total (H.filter (fun i => i ∉ E j)) E ≤
    total (H.filter (fun i => v ∉ E i)) E +
      total (H.filter (fun i => i ∉ E j)) (fun i => E i \ E j) := by
    simp only [total, mul_sum, sum_filter]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases he : i ∈ E j <;> by_cases hv' : v ∈ E i <;> simp [he,hv']
    · unfold weight; positivity
    · exact contraction_doubles hv' hv
    · linarith [contracting_increases (A := E i) (B := E j)]
  have hsum : total W E + total (H.filter (fun i => i ∉ E j)) E = total H E := by
    unfold total W
    exact sum_filter_add_sum_filter_not _ _ _
  linarith

theorem growth_combine {W W₀ W₁ : ℝ} (h : 2 * W - 2 ≤ W₀ + W₁) :
    growth W ≤ growth W₀ + growth W₁ := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold growth
  let a := Real.log 2 * W₀ / 2
  let b := Real.log 2 * W₁ / 2
  have hmain : (Real.log 2) * W ≤ a + b + Real.log 2 := by
    dsimp [a,b]
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr h)]
  calc
    _ ≤ Real.exp (a+b+Real.log 2) := Real.exp_le_exp.mpr hmain
    _ = 2 * Real.exp a * Real.exp b := by rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]; ring
    _ ≤ Real.exp (a+a) + Real.exp (b+b) := by
      rw [Real.exp_add,Real.exp_add]
      nlinarith [sq_nonneg (Real.exp a - Real.exp b)]
    _ = _ := by dsimp [a,b]; ring_nf

/-- Distinct-representative (binary) theorem, in equivalent exponential form.
The label i itself is its distinct representative; E may repeat edge sets. -/
theorem sdr_binary (S H : Finset V) (E : V → Finset V)
    (head : ∀ i ∈ H, i ∈ E i) (supports : ∀ i ∈ H, E i ⊆ S) :
    growth (total H E) ≤ (profiles S H E).card := by
  classical
  induction S using Finset.strongInductionOn generalizing H E with
  | _ S ih =>
    by_cases hz : H = ∅
    · subst H
      have hne : (profiles S ∅ E).Nonempty :=
        ⟨profile ∅ E ∅, mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _),rfl⟩⟩
      simpa [growth,total] using (show (1:ℝ) ≤ (profiles S ∅ E).card by
        exact_mod_cast (card_pos.mpr hne))
    · have hne : H.Nonempty := nonempty_iff_ne_empty.mpr hz
      obtain ⟨j, hj, hshort⟩ := Finset.exists_min_image H (fun i => (E i).card) hne
      have hv := head j hj
      have hS := supports j hj
      have hjS := hS hv
      let H₀ := H.filter (fun i => j ∉ E i)
      let H₁ := H.filter (fun i => i ∉ E j)
      have hs0 : S.erase j ⊂ S := erase_ssubset hjS
      have hs1 : S \ E j ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => (mem_sdiff.mp (he.symm ▸ hjS)).2 hv⟩
      have h₀ := ih (S.erase j) hs0 H₀ E
        (fun i hi => head i (mem_filter.mp hi).1)
        (fun i hi => subset_erase.mpr ⟨supports i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
      have h₁ := ih (S \ E j) hs1 H₁ (fun i => E i \ E j)
        (fun i hi => mem_sdiff.mpr ⟨head i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
        (fun i hi a ha => mem_sdiff.mpr ⟨supports i (mem_filter.mp hi).1 (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩)
      have hc := branch_card S H E hj hv hS
      have he := growth_combine (branch_weight H E hv hshort)
      have hcr : ((profiles (S.erase j) H₀ E).card : ℝ) +
          ((profiles (S \ E j) H₁ (fun i => E i \ E j)).card : ℝ) ≤
          (profiles S H E).card := by exact_mod_cast hc
      exact he.trans ((add_le_add h₀ h₁).trans hcr)

/-- Theorem 1 of companion/headed.md and the binary step of chains/exact.md,
using the natural-log rendition of log₂. -/
theorem sdr_binary_log (S H : Finset V) (E : V → Finset V)
    (head : ∀ i ∈ H, i ∈ E i) (supports : ∀ i ∈ H, E i ⊆ S) :
    Real.log 2 * total H E ≤ Real.log (profiles S H E).card := by
  have h := sdr_binary S H E head supports
  unfold growth at h
  simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) h)

end FranklBinary

#print axioms FranklBinary.sdr_binary_log
