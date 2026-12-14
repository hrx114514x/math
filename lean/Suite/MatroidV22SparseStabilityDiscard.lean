import Suite.MatroidV22SparseStabilityMass
import Suite.MatroidV10SparseStabilitySelect

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E G : Type} [DecidableEq E] [DecidableEq G]

/-- Initial deletion in Theorem 8: charge the blocked labels, cheaper clients,
and nonplane equal-price blocks. The last cost is charged on the actual
discard set, with the exact cutoff (1/(2d-1)). -/
theorem sparse_stability_initial_discard
    (S U : Finset E) (Gset : Finset G) (Q B : G → Finset E)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (Δ : G → ℝ)
    (d k p : ℝ) (hd : 0<2*d-1) (hk : 0≤k)
    (hΔ : ∀ g∈Gset,0≤Δ g)
    (hCover : S⊆U ∪ (Gset.biUnion B) ∪ (Gset.biUnion Q))
    (hU : rankLoad x U≤k*p) (hQ : ∀ g∈Gset,rankLoad x (Q g)≤2*k) :
    let J := Gset.filter (fun g => Δ g<1/(2*d-1))
    rankLoad x (S\J.biUnion Q)≤ k*p+(∑ g ∈ Gset,rankLoad x (B g))+
      2*k*(2*d-1)*(∑ g ∈ Gset,Δ g) := by
  classical
  let J := Gset.filter (fun g => Δ g<1/(2*d-1))
  let Bad := Gset\J
  have hCs (g : G) (hg : g∈Bad) : rankLoad x (Q g)≤2*k*(2*d-1)*Δ g := by
    have hg₁ := (Finset.mem_sdiff.mp hg).1
    have hg₂ := (Finset.mem_sdiff.mp hg).2
    have hh : 1/(2*d-1)≤Δ g := by
      apply le_of_not_gt
      intro hh
      exact hg₂ (Finset.mem_filter.mpr ⟨hg₁,hh⟩)
    have hOne : 1≤Δ g*(2*d-1) := (div_le_iff₀ hd).mp hh
    have hK := mul_le_mul_of_nonneg_left hOne (show 0≤2*k by positivity)
    linarith only [hQ g hg₁,hK,mul_assoc (2*k) (2*d-1) (Δ g),mul_comm (2*d-1) (Δ g)]
  have hSet : S\J.biUnion Q⊆U ∪ (Gset.biUnion B) ∪ (Bad.biUnion Q) := by
    intro e he
    obtain ⟨he,hNo⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_union.mp (hCover he) with h|h
    · exact Finset.mem_union_left _ h
    · obtain ⟨g,hg,hq⟩ := Finset.mem_biUnion.mp h
      have hBad : g∈Bad :=
        Finset.mem_sdiff.mpr ⟨hg,fun hJ => hNo (Finset.mem_biUnion.mpr ⟨g,hJ,hq⟩)⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hBad,hq⟩)
  have hUnion (A B : Finset E) : rankLoad x (A∪B)≤rankLoad x A+rankLoad x B := by
    unfold rankLoad
    have hEq := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)
    have hNon : 0≤∑ e ∈ A∩B,x e := Finset.sum_nonneg (fun e _ => hx e)
    linarith
  have hBadCost : rankLoad x (Bad.biUnion Q)≤2*k*(2*d-1)*(∑ g ∈ Gset,Δ g) := by
    apply (rank_load_biUnion_le x hx _ _).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (fun g hg => hCs g hg)).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun g hg _ => mul_nonneg (mul_nonneg (by positivity) hd.le) (hΔ g hg))
  change rankLoad x (S\J.biUnion Q)≤_
  apply (Finset.sum_le_sum_of_subset_of_nonneg hSet (fun e _ _ => hx e)).trans
  have h₁ := hUnion (U ∪ Gset.biUnion B) (Bad.biUnion Q)
  have h₂ := hUnion U (Gset.biUnion B)
  have h₃ := rank_load_biUnion_le x hx Gset B
  change rankLoad x (U ∪ Gset.biUnion B ∪ Bad.biUnion Q) ≤ _
  linarith only [h₁,h₂,h₃,hU,hBadCost]

#print axioms sparse_stability_initial_discard
end
end MatroidBounds
