import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- Finite actual history assembly at a deterministic pivot. Good
continuation mass is charged once against the total prefix law, and the
bad prefixes are charged against their own mass. -/
theorem actual_pivot_full_block_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (W : Finset (SmoothHistory P hP k b))
    (F : ∀ x : SmoothHistory P hP k b, Finset
      (SmoothHistory P hP m (smoothHistoryEndpoint hP k b x)))
    (X : Finset (SmoothHistory P hP (m+k) b))
    (bad : SmoothHistory P hP k b → Prop) (c β : ℝ≥0∞)
    (hX : ∀ t ∈ X, let a := splitSmoothHistory hP m k b t; a.1 ∈ W ∧ a.2 ∈ F a.1)
    (hBad : ∑ x ∈ W.filter bad, smoothHistoryWeight hP k b x ≤ β)
    (hGood : ∀ x ∈ W, ¬bad x →
      (∑ y ∈ F x, smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x) y) ≤ c) :
    (∑ t ∈ X, smoothHistoryWeight hP (m+k) b t) ≤ c + β := by
  let f := splitSmoothHistory hP m k b
  let p := smoothHistoryWeight hP k b
  let r := fun x => smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x)
  have hs : X.image f ⊆ W.sigma F := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_sigma.mpr (hX t ht)
  have h1 : (∑ t ∈ X, smoothHistoryWeight hP (m+k) b t) ≤
      ∑ x ∈ W, p x * ∑ y ∈ F x, r x y := by
    calc
      _ = ∑ a ∈ X.image f, p a.1 * r a.1 a.2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
        exact Finset.sum_congr rfl (fun t _ => splitSmoothHistory_weight_mul hP m k b t)
      _ ≤ ∑ a ∈ W.sigma F, p a.1 * r a.1 a.2 := Finset.sum_le_sum_of_subset hs
      _ = _ := by simp only [Finset.sum_sigma, Finset.mul_sum]
  have hR (x : SmoothHistory P hP k b) : ∑ y ∈ F x, r x y ≤ 1 := by
    have hh := ENNReal.sum_le_tsum (F x) (f := r x)
    exact hh.trans_eq (smoothHistoryLaw_total P hP m _)
  have hP1 : ∑ x ∈ W.filter (fun x => ¬ bad x), p x ≤ 1 := by
    have hh := ENNReal.sum_le_tsum (W.filter (fun x => ¬bad x)) (f := p)
    exact hh.trans_eq (smoothHistoryLaw_total P hP k b)
  have hp : (∑ x ∈ W.filter bad, p x * ∑ y ∈ F x, r x y) ≤ β := by
    apply le_trans (Finset.sum_le_sum (fun x _ => mul_le_mul_left' (hR x) (p x))) _
    simpa using hBad
  have hg : (∑ x ∈ W.filter (fun x => ¬bad x), p x * ∑ y ∈ F x, r x y) ≤ c := by
    calc
      _ ≤ ∑ x ∈ W.filter (fun x => ¬bad x), p x * c :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_left'
          (hGood x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2) (p x))
      _ = (∑ x ∈ W.filter (fun x => ¬bad x), p x) * c := (Finset.sum_mul ..).symm
      _ ≤ c := by simpa using mul_le_mul_right' hP1 c
  have he := Finset.sum_filter_add_sum_filter_not W bad (fun x => p x * ∑ y ∈ F x, r x y)
  apply h1.trans
  rw [← he, add_comm]
  exact add_le_add hg hp

theorem actual_pivot_full_block_uniform_gap {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (W : Finset (SmoothHistory P hP k b))
    (F : ∀ x : SmoothHistory P hP k b, Finset
      (SmoothHistory P hP m (smoothHistoryEndpoint hP k b x)))
    (X : Finset (SmoothHistory P hP (m+k) b))
    (bad : SmoothHistory P hP k b → Prop)
    (hX : ∀ t ∈ X, let a := splitSmoothHistory hP m k b t; a.1 ∈ W ∧ a.2 ∈ F a.1)
    (hBad : ∑ x ∈ W.filter bad, smoothHistoryWeight hP k b x ≤ ENNReal.ofReal (1/131072))
    (hGood : ∀ x ∈ W, ¬bad x →
      (∑ y ∈ F x, smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x) y) ≤
        ENNReal.ofReal (1-1/65536)) :
    (∑ t ∈ X, smoothHistoryWeight hP (m+k) b t) ≤ ENNReal.ofReal (1-1/131072) := by
  apply (actual_pivot_full_block_bound hP m k b W F X bad _ _ hX hBad hGood).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms actual_pivot_full_block_bound
#print axioms actual_pivot_full_block_uniform_gap
end
end QuantitativePratt
