import Suite.PrattV40QuantitativePrimeGridVertexThreshold
import Suite.PrattV40QuantitativeFactorialTailElementary
import Suite.PrattV40QuantitativeBadGridThreeUnion
import Suite.PrattV40QuantitativeElementaryBadBranchAbsorb

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

def sourceGridSingleBad (T : Finset ℕ) (k : ℕ)
    (U : ∀ p : T, Finset (Fin p.val)) (x : TargetDigitGrid T) : Prop :=
  k ≤ ((Finset.univ : Finset T).filter (fun p => x p ∈ U p)).card

def sourceGridMatchingBad (T : Finset ℕ) (k : ℕ) (I : Finset (T×T))
    (L : ∀ e : T×T,Finset (Fin e.1.val × Fin e.2.val)) (x : TargetDigitGrid T) : Prop :=
  ∃ S : Finset (T×T), (S ⊆ I ∧ S.card = k ∧ IsResidueMatching S) ∧
    ∀ e : S,(x e.val.1,x e.val.2) ∈ L e.val

set_option maxHeartbeats 350000 in
/-- Complete elementary three-branch probability calculation on the
true target digit grid. All probabilities are derived from cardinality,
including the independent-coordinate factorial matching factor. -/
theorem source_three_actual_bad_grid_elementary :
    ∀ᶠ n : ℝ in atTop, ∀ (T : Finset ℕ) (hp : ∀ p : T, 0 < p.val)
      (k : ℕ) (U V : ∀ p : T, Finset (Fin p.val)) (I : Finset (T×T))
      (hI : ∀ e ∈ I,e.1 ≠ e.2)
      (L : ∀ e : T×T, Finset (Fin e.1.val × Fin e.2.val)),
      (11/200)*n ≤ (k:ℝ)*Real.log n →
      (∑ p : T, ((U p).card:ℝ)/p.val) ≤ Real.exp ((14/100)*Real.log n) →
      (∑ p : T, ((V p).card:ℝ)/p.val) ≤ Real.exp ((14/100)*Real.log n) →
      (∑ e ∈ I, ((L e).card:ℝ)/((e.1.val:ℝ)*e.2.val)) ≤ Real.exp ((14/100)*Real.log n) →
      (Nat.card {x : TargetDigitGrid T // sourceGridSingleBad T k U x ∨
        sourceGridSingleBad T k V x ∨ sourceGridMatchingBad T k I L x}:ℝ) ≤
        ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(9/200)*n) := by
  filter_upwards [factorial_bad_mass_elementary_at_source_scales,
    eventually_ge_atTop (2000:ℝ)] with n hF hn
  intro T hp k U V I hI L hk hU hV hL
  let W₁ := ∑ p : T, ((U p).card:ℝ)/p.val
  let W₂ := ∑ p : T, ((V p).card:ℝ)/p.val
  let W₃ := ∑ e ∈ I, ((L e).card:ℝ)/((e.1.val:ℝ)*e.2.val)
  let β := Real.exp (-(23/500)*n)
  have h1 : 0 ≤ W₁ := Finset.sum_nonneg (fun _ _ => by positivity)
  have h2 : 0 ≤ W₂ := Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : 0 ≤ W₃ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hu := (source_prime_grid_vertex_threshold T hp k U).trans (hF k W₁ hk h1 hU)
  have hv := (source_prime_grid_vertex_threshold T hp k V).trans (hF k W₂ hk h2 hV)
  have hh := (bad_matching_prime_grid_bound T hp I k hI L).trans (hF k W₃ hk h3 hL)
  have H := actual_bad_grid_three_union_proportion T (fun p hp' => hp ⟨p,hp'⟩)
    (sourceGridSingleBad T k U) (sourceGridSingleBad T k V) (sourceGridMatchingBad T k I L)
    β β β hu hv hh
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : β+β+β = 3*β := by ring
  rw [he]
  exact elementary_three_bad_branches_exp n hn

#print axioms source_three_actual_bad_grid_elementary
end
end QuantitativePratt
