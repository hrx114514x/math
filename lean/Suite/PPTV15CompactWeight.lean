import Suite.PPTV15CompactCover

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {Y I U : Type} [TopologicalSpace Y] [Fintype I] [DecidableEq I]

/-- Convert local estimates for each allowed support into one global
weighted inequality on a compact domain. The coordinate weights are
in [0,1], as squared norms of projected unit vectors are. The local
bounds correspond to the finite anchor decompositions. -/
theorem compact_uniform_weighted_witness (K : Set Y) (hc : IsCompact K) (hn : K.Nonempty)
    (G : Finset (Finset I)) (w : I→Y→ℝ) (hw : ∀ i, Continuous (w i))
    (h0 : ∀ i y, 0≤w i y) (h1 : ∀ i y, y∈K → w i y≤1)
    (hcover : ∀ y∈K, ∃ S∈G, ∀ i∈S, 0<w i y)
    (f : I→U→ℝ) (hf : ∀ i u, 0≤f i u) (A : U→ℝ) (C : ℝ) (hC : 0<C)
    (hLocal : ∀ S∈G, ∀ u, A u≤C*∑ i∈S, f i u) :
    ∃ c : ℝ, 0<c ∧ ∀ y∈K, ∀ u, c*A u ≤ ∑ i, w i y*f i u := by
  obtain ⟨e,ep,el⟩ := compact_cover_weight_bound K hc hn G w hw h0 hcover
  have ne : 0 < G.card := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨S,hs,_⟩ := hcover y hy
    exact Finset.card_pos.mpr ⟨S,hs⟩
  have den : 0<C*(G.card:ℝ) := by positivity
  refine ⟨e/(C*(G.card:ℝ)),div_pos ep den,fun y hy u => ?_⟩
  by_cases eA : 0≤A u
  · let F := ∑ i, w i y*f i u
    have aux (S : Finset I) (hS : S∈G) : (∏ i∈S,w i y)*A u≤C*F := by
      let sc := ∏ i∈S,w i y
      have s0 : 0≤sc := Finset.prod_nonneg (fun i _ => h0 i y)
      calc
        _ ≤ sc*(C*∑ i∈S,f i u) := mul_le_mul_of_nonneg_left (hLocal S hS u) s0
        _ = C*(∑ i∈S, sc*f i u) := by rw [← Finset.mul_sum]; ring
        _ ≤ C*F := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          have ee : (∑ i∈S,sc*f i u)≤∑ i∈S,w i y*f i u := by
            apply Finset.sum_le_sum
            intro i hi
            apply mul_le_mul_of_nonneg_right _ (hf i u)
            have hprod : (∏ j∈S.erase i,w j y)≤1 :=
              Finset.prod_le_one (fun j _ => h0 j y) (fun j _ => h1 j y hy)
            have he : sc=(∏ j∈S.erase i,w j y)*w i y := by
              exact (Finset.prod_erase_mul _ _ hi).symm
            rw [he]
            simpa using mul_le_mul_of_nonneg_right hprod (h0 i y)
          exact ee.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (h0 i y) (hf i u)))
    have H := Finset.sum_le_sum (fun S hs => aux S hs)
    rw [← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at H
    have e' := mul_le_mul_of_nonneg_right (el y hy) eA
    have h : e*A u≤(C*(G.card:ℝ))*F := by nlinarith
    change e/(C*(G.card:ℝ))*A u≤F
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ den).mpr (by nlinarith)
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos (div_pos ep den).le (le_of_not_ge eA))
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (h0 i y) (hf i u))

#print axioms compact_uniform_weighted_witness
end
end LeanSuite.PPTSlot
