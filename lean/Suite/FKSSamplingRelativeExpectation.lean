import Suite.FKSSamplingRelativePointwise
import Suite.FKSSamplingPriceDensityMass

namespace FKS
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def relativeHighKernel (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (e f : E) : ℝ :=
  if τ≤h e ∧ τ≤h f ∧ ¬Disjoint (ed e) (ed f) then linkRelativePrice h e f else 0

theorem tagged_price_sum_to_pairs (ed : E→Finset V) (h : E→ℝ) (a b : Finset E) :
    (∑ i∈taggedMatchingLinks ed a b,linkRelativePrice h i.1.val i.2.val)=
      ∑ e∈a,∑ f∈b,if ¬Disjoint (ed e) (ed f) then linkRelativePrice h e f else 0 := by
  classical
  unfold taggedMatchingLinks
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [matchingLinkAdj]
  simp_rw [← Finset.not_disjoint_iff_nonempty_inter]
  let K (e f : E) := if ¬Disjoint (ed e) (ed f) then linkRelativePrice h e f else 0
  change (∑ e : ↥a,∑ f : ↥b,K e.val f.val)=∑ e∈a,∑ f∈b,K e f
  calc
    _ = ∑ e : ↥a,∑ f∈b,K e.val f := by
      apply Finset.sum_congr rfl
      intro e _
      exact (Finset.sum_subtype b (fun _ => Iff.rfl) (K e.val)).symm
    _ = _ := (Finset.sum_subtype a (fun _ => Iff.rfl) (fun e =>∑ f∈b,K e f)).symm

theorem actual_relative_price_kernel (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :
    highRelativePriceSum ed h τ s t=∑ e∈s,∑ f∈t,relativeHighKernel ed h τ e f := by
  classical
  rw [highRelativePriceSum,tagged_price_sum_to_pairs,priceHigh,priceHigh,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : τ≤h e
  · rw [if_pos he,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : τ≤h f <;> simp [hf,he,relativeHighKernel]
  · rw [if_neg he]
    simp [he,relativeHighKernel]

theorem actual_expected_relative_price (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (P : Finset E→ℝ) :
    independentMean P (highRelativePriceSum ed h τ)=
      ∑ e,∑ f,marginal P e*marginal P f*relativeHighKernel ed h τ e f := by
  change independentMean P (fun s t =>highRelativePriceSum ed h τ s t)=_
  simp_rw [actual_relative_price_kernel]
  exact expected_independent_links P P (relativeHighKernel ed h τ)

theorem high_relative_price_trivial_cap (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) (hH : ∀ e,0≤h e) (n : ℕ) (hs : s.card≤n) (ht : t.card≤n) :
    highRelativePriceSum ed h τ s t≤(n:ℝ)^2 := by
  rw [actual_relative_price_kernel]
  have hI (e f : E) : relativeHighKernel ed h τ e f≤1 := by
    unfold relativeHighKernel
    split
    · exact (link_relative_price_bounds h e f (hH f)).2
    · norm_num
  calc
    _ ≤ ∑ _e∈s,∑ _f∈t,(1:ℝ) := Finset.sum_le_sum (fun e _=>Finset.sum_le_sum (fun f _=>hI e f))
    _ = (s.card:ℝ)*(t.card:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hS : (s.card:ℝ)≤n := by exact_mod_cast hs
      have hT : (t.card:ℝ)≤n := by exact_mod_cast ht
      simpa only [pow_two] using mul_le_mul hS hT (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms actual_expected_relative_price
end
end FKS
