import Suite.FKSSamplingRobustFlip

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem single_insert_price_eq (ed : E→Finset V) (h : E→ℝ) (m : Finset E)
    (e : E) (he : (ed e).Nonempty) :
    (∑ u∈insertionMove ed m {e},h u) =
      (∑ u∈m,h u)-(∑ u∈blockers ed m e,h u)+h e := by
  classical
  let B := blockers ed m e
  have hB : B⊆m := Finset.filter_subset _ _
  have hD : Disjoint (m \ B) {e} := by
    apply Finset.disjoint_left.mpr
    intro u hm he'
    have H := Finset.mem_singleton.mp he'
    subst u
    obtain ⟨v,hv⟩ := he
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hm).1,fun H => (Finset.disjoint_left.mp H) hv hv⟩)
  unfold insertionMove
  rw [Finset.singleton_biUnion,Finset.sum_union hD,Finset.sum_singleton]
  have H := Finset.sum_sdiff hB (f:=h)
  linarith only [H]

theorem missed_client_new_blockers_subset_erase (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s a b : Finset E) (e f : E) (hf : f∈a)
    (hMiss : ∀ g∈b,Disjoint (ed g) (ed e)) :
    blockers ed (samplingFlip ed h τ s a b) e⊆(blockers ed s e).erase f := by
  intro g hg
  obtain ⟨hM,hG⟩ := Finset.mem_filter.mp hg
  rcases Finset.mem_union.mp hM with H|H
  · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp H).1,hG⟩⟩
    intro HE
    exact (Finset.mem_sdiff.mp H).2 (Finset.mem_union_left _ (HE.symm ▸ hf))
  · exact (hG (hMiss g H).symm).elim

/-- The manuscript's actual flip-followed-by-insertion test forces
    a retained weak client of a removed pivot to be blocked inside the
    incoming component. No additivity of tested moves is assumed. -/
theorem clean_flip_retained_client_covered (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (s t a b : Finset E) (e f : E)
    (hne : ∀ e,(ed e).Nonempty) (hp : ∀ e,0≤h e)
    (hτ : 0<τ) (hσ : σ≤1/1000) (hℓ : ℓ≤1/50)
    (ha : a⊆priceHigh h τ s) (hb : b⊆priceHigh h τ t)
    (hC₁ : b.biUnion (blockers ed (priceHigh h τ s))⊆a)
    (hC₂ : a.biUnion (blockers ed (priceHigh h τ t))⊆b)
    (hClean : (∑ u∈b,lowInterference ed h τ s u)+(∑ v∈a,lowInterference ed h τ t v)≤σ*τ)
    (hTest₁ : (∑ u∈samplingFlip ed h τ s a b,h u)≤(∑ u∈s,h u)+σ*τ)
    (hTest₂ : (∑ u∈samplingFlip ed h τ t b a,h u)≤(∑ u∈t,h u)+σ*τ)
    (hPost : (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u)≤(∑ u∈s,h u)+σ*τ)
    (hf : f∈a) (hfB : f∈blockers ed (priceHigh h τ s) e)
    (hEL : lowInterference ed h τ s e≤σ*τ)
    (hWeak : loss ed (priceHigh h τ s) h e-h f/2≤ℓ*τ) :
    ∃ g∈b,¬Disjoint (ed g) (ed e) := by
  classical
  by_contra! hMiss
  have hB := missed_client_new_blockers_subset_erase ed h τ s a b e f hf hMiss
  have Hfb : f∈blockers ed s e := by
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hfB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hd⟩
  have hBcost : (∑ u∈blockers ed (samplingFlip ed h τ s a b) e,h u)+h f≤
      ∑ u∈blockers ed s e,h u := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg hB (fun u _ _ => hp u)
    have HE := Finset.sum_erase_add (blockers ed s e) h Hfb
    linarith only [H,HE]
  have hFB : τ≤h f := (Finset.mem_filter.mp (ha hf)).2
  have Hflip := samplingFlip_price_eq ed h τ s a b hne ha hC₁
  have HflipCosts := sampling_flip_low_price_budget ed h τ s b hp
  have Hbal := (clean_flip_price_balance ed h τ σ s t a b hne hp ha hb hC₁ hC₂ hClean hTest₁ hTest₂).2
  have HN : 0≤∑ v∈a,lowInterference ed h τ t v :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun v _ => hp v))
  have hLow : ∑ u∈samplingRemovedLow ed h τ s b,h u≤σ*τ := by
    linarith only [HflipCosts,hClean,HN]
  have Hinsert := single_insert_price_eq ed h (samplingFlip ed h τ s a b) e (hne e)
  have hWhole := weight_blockers_high_low ed h τ s e
  unfold loss at hWhole hWeak
  have hSigma := mul_le_mul_of_nonneg_right hσ hτ.le
  have hL := mul_le_mul_of_nonneg_right hℓ hτ.le
  linarith only [hBcost,hFB,Hflip,Hbal,hLow,Hinsert,hWhole,hWeak,hEL,hPost,hSigma,hL,hτ]

#print axioms clean_flip_retained_client_covered
end
end FKS
