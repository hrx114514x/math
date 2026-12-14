import Suite.FKSSamplingRobustCoverPrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An actual clean path-opening flip has to bring an incoming blocker
of a high edge whose unique high blocker it removed. -/
theorem opening_path_flip_covers (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s t a b : Finset E) (e f : E)
    (hne : ∀ e,(ed e).Nonempty) (hp : ∀ e,0≤h e)
    (hτ : 0<τ) (hσ : σ<1/5) (hE : τ≤h e)
    (ha : a⊆priceHigh h τ s) (hb : b⊆priceHigh h τ t)
    (hC₁ : b.biUnion (blockers ed (priceHigh h τ s))⊆a)
    (hC₂ : a.biUnion (blockers ed (priceHigh h τ t))⊆b)
    (hClean : (∑ u∈b,lowInterference ed h τ s u)+(∑ v∈a,lowInterference ed h τ t v)≤σ*τ)
    (hTest₁ : (∑ u∈samplingFlip ed h τ s a b,h u)≤(∑ u∈s,h u)+σ*τ)
    (hTest₂ : (∑ u∈samplingFlip ed h τ t b a,h u)≤(∑ u∈t,h u)+σ*τ)
    (hPost : (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u)≤(∑ u∈s,h u)+σ*τ)
    (hf : f∈a) (hfB : blockers ed (priceHigh h τ s) e = {f})
    (hEL : lowInterference ed h τ s e≤σ*τ) :
    ∃ g∈b,¬Disjoint (ed g) (ed e) := by
  classical
  by_contra! hMiss
  have hB := missed_client_new_blockers_subset_erase ed h τ s a b e f hf hMiss
  have Hfb : f∈blockers ed s e := by
    have H : f∈blockers ed (priceHigh h τ s) e := by simp [hfB]
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp H
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hd⟩
  have hBcost : (∑ u∈blockers ed (samplingFlip ed h τ s a b) e,h u)+h f≤
      ∑ u∈blockers ed s e,h u := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg hB (fun u _ _ => hp u)
    have HE := Finset.sum_erase_add (blockers ed s e) h Hfb
    linarith only [H,HE]
  have Hflip := samplingFlip_price_eq ed h τ s a b hne ha hC₁
  have HflipCosts := sampling_flip_low_price_budget ed h τ s b hp
  have Hbal := (clean_flip_price_balance ed h τ σ s t a b hne hp ha hb hC₁ hC₂ hClean hTest₁ hTest₂).2
  have HN : 0≤∑ v∈a,lowInterference ed h τ t v := by
    apply Finset.sum_nonneg; intro v _
    exact Finset.sum_nonneg (fun w _ => hp w)
  have hLow : ∑ u∈samplingRemovedLow ed h τ s b,h u≤σ*τ := by
    linarith only [HflipCosts,hClean,HN]
  have Hinsert := single_insert_price_eq ed h (samplingFlip ed h τ s a b) e (hne e)
  have Hwhole := weight_blockers_high_low ed h τ s e
  unfold loss at Hwhole
  rw [hfB,Finset.sum_singleton] at Hwhole
  have hSigma := mul_lt_mul_of_pos_right hσ hτ
  linarith only [hBcost,Hflip,Hbal,hLow,Hinsert,Hwhole,hEL,hPost,hE,hSigma]

/-- If the other endpoint is absent from the third high matching,
the new incoming blocker really occupies the desired endpoint. -/
theorem opening_path_flip_covers_missing_endpoint (ed : E→Finset V)
    (b : Finset E) (e : E) (v w : V)
    (he : ed e={v,w})
    (hmiss : ∀ g∈b,w∉ed g) (hcover : ∃ g∈b,¬Disjoint (ed g) (ed e)) :
    ∃ g∈b, v∈ed g := by
  obtain ⟨g,hg,hD⟩ := hcover
  refine ⟨g,hg,?_⟩
  obtain ⟨z,hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hD
  have H := (Finset.mem_inter.mp hz).2
  rw [he] at H
  rcases Finset.mem_insert.mp H with rfl|H
  · exact (Finset.mem_inter.mp hz).1
  · rw [Finset.mem_singleton.mp H] at hz
    exact (hmiss g hg (Finset.mem_inter.mp hz).1).elim

#print axioms opening_path_flip_covers
#print axioms opening_path_flip_covers_missing_endpoint
end
end FKS
