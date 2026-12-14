import Suite.PrattV40QuantitativeHit
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- The manuscript's fixed-pivot two-branch local obstruction on one
coupled sample space. If virtual light probability is less than half
there is immediate failure. Otherwise actual light excludes every hit,
and the verified second-moment lower bound gives a uniform loss. -/
theorem coupled_continuation_light_bound {Ω : Type*}
    (W G A : Finset Ω) (ρ Z : Ω → ℝ) (m K : ℝ)
    (hm : 0 ≤ m) (hK : 0 < K)
    (hw : ∀ x ∈ W, 0 ≤ ρ x) (hz : ∀ x ∈ W, 0 ≤ Z x)
    (hTotal : (∑ x ∈ W, ρ x) = 1)
    (hAG : A ⊆ G) (hGW : G ⊆ W)
    (hAvoid : ∀ x ∈ A, Z x = 0)
    (hMoments : 1/2 ≤ ∑ x ∈ G, ρ x →
      m ≤ ∑ x ∈ W, ρ x * Z x ∧ (∑ x ∈ W, ρ x * (Z x)^2) ≤ K) :
    (∑ x ∈ A, ρ x) ≤ 1 - min (1/2) (m^2/K) := by
  classical
  have ha := Finset.sum_le_sum_of_subset_of_nonneg hAG (fun x hx _ => hw x (hGW hx))
  by_cases hG : (1/2 : ℝ) ≤ ∑ x ∈ G, ρ x
  · obtain ⟨h1,h2⟩ := hMoments hG
    let H := W.filter (fun x => 0 < Z x)
    have hH : m^2/K ≤ ∑ x ∈ H, ρ x := finite_hit_mass W ρ Z m K hm hK hw hz h1 h2
    have hd : Disjoint A H := by
      rw [Finset.disjoint_left]
      intro x hx hxh
      exact (ne_of_gt (Finset.mem_filter.mp hxh).2) (hAvoid x hx)
    have hU : A ∪ H ⊆ W := Finset.union_subset (hAG.trans hGW) (Finset.filter_subset _ _)
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hU (fun x hx _ => hw x hx)
    rw [Finset.sum_union hd, hTotal] at hh
    linarith [min_le_right (1/2 : ℝ) (m^2/K)]
  · linarith [min_le_left (1/2 : ℝ) (m^2/K)]

/-- Transfer the uniform conditional loss from each remaining good
pivot, after discarding an exceptional mass of light prefixes. -/
theorem collect_good_pivot_obstructions {Ω : Type*} (W : Finset Ω)
    (bad : Ω → Prop) [DecidablePred bad] (ρ u : Ω → ℝ) (δ ε : ℝ)
    (hδ : δ ≤ 1) (hρ : ∀ x ∈ W, 0 ≤ ρ x)
    (hTotal : (∑ x ∈ W, ρ x) ≤ 1)
    (hu : ∀ x ∈ W, u x ≤ 1) (hgood : ∀ x ∈ W, ¬bad x → u x ≤ 1-δ)
    (hbad : (∑ x ∈ W.filter bad, ρ x) ≤ ε) :
    (∑ x ∈ W, ρ x * u x) ≤ 1-δ+ε := by
  classical
  let G := W.filter (fun q => ¬bad q)
  let B := W.filter bad
  have hs (f : Ω → ℝ) : (∑ x ∈ B, f x) + (∑ x ∈ G, f x) = ∑ x ∈ W, f x :=
    Finset.sum_filter_add_sum_filter_not W bad f
  have hb : (∑ x ∈ B, ρ x * u x) ≤ ε :=
    (Finset.sum_le_sum (fun x hx => by
      have h := Finset.mem_filter.mp hx
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu x h.1) (hρ x h.1))).trans hbad
  have hρG := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun q => ¬bad q) W)
    (fun x hx _ => hρ x hx)).trans hTotal
  have hg : (∑ x ∈ G, ρ x * u x) ≤ 1-δ := by
    have hm := Finset.sum_le_sum (s := G) (fun x hx => by
      have h := Finset.mem_filter.mp hx
      exact mul_le_mul_of_nonneg_left (hgood x h.1 h.2) (hρ x h.1))
    rw [← Finset.sum_mul] at hm
    exact hm.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hρG (sub_nonneg.mpr hδ))
  rw [← hs]
  linarith

#print axioms collect_good_pivot_obstructions

#print axioms coupled_continuation_light_bound
end QuantitativePratt
