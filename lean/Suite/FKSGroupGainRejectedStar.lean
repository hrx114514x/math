import Suite.FKSGroupGainCleanTwoSide
import Suite.FKSSamplingRobustCoverPrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- On a clean nonboundary star whose leaves are all strictly rejected,
no retained, nondeleted two-edge client can contribute a charge
to a star missing its center. The covering label is extracted from
the actual tested flip and shown to be the unique sampled high
blocker, not supplied as an independent pricing hypothesis. -/
theorem gain_rejected_star_excludes_retained_client
    (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (s t b : Finset E) (e f : E) (v w : V)
    (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (hef : ed e={v,w}) (ht : Matching ed t)
    (hf : f∈priceHigh h τ s) (hb : b⊆priceHigh h τ t)
    (hC₁ : b.biUnion (blockers ed (priceHigh h τ s))⊆{f})
    (hC₂ : ({f}:Finset E).biUnion (blockers ed (priceHigh h τ t))⊆b)
    (hClean : (∑ u∈b,lowInterference ed h τ s u)
       + lowInterference ed h τ t f≤σ*τ)
    (hTest₁ : (∑ u∈samplingFlip ed h τ s {f} b,h u)≤(∑ u∈s,h u)+σ*τ)
    (hTest₂ : (∑ u∈samplingFlip ed h τ t b {f},h u)≤(∑ u∈t,h u)+σ*τ)
    (hPost : (∑ u∈insertionMove ed (samplingFlip ed h τ s {f} b) {e},h u)≤
      (∑ u∈s,h u)+σ*τ)
    (hWeak : A.usable e ∧ A.pivot e=f ∧ A.offset e≤ℓ*τ)
    (hET : e∈T.active) (hLT : lowInterference ed h τ t e≤σ*τ)
    (hMiss : ∀ g∈priceHigh h τ t,v∉ed g)
    (hLeaves : ∀ g∈b,h g<h f/2-(ℓ+20*σ)*τ) : False := by
  classical
  have hfB := (A.pivot_spec e hWeak.1).1
  rw [hWeak.2.1] at hfB
  have hW : loss ed (priceHigh h τ s) h e-h f/2≤ℓ*τ := by
    have HH := hWeak.2.2
    rwa [TolerantSamplingDraw.offset,hWeak.2.1] at HH
  have hClean' : (∑ u∈b,lowInterference ed h τ s u)+
      (∑ u∈({f}:Finset E),lowInterference ed h τ t u)≤σ*τ := by
    simpa only [Finset.sum_singleton] using hClean
  obtain ⟨g,hgb,hge⟩ := clean_flip_retained_client_covered ed h τ σ ℓ s t {f} b e f
    A.inhabitedEdges A.price_nonneg A.τpos A.σsmall A.ℓsmall
    (Finset.singleton_subset_iff.mpr hf) hb hC₁ hC₂ hClean' hTest₁ hTest₂ hPost
    (Finset.mem_singleton_self _) hfB hWeak.1.2 hW
  have hM : Matching ed ({e}:Finset E) := by
    intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have HT := T.insertion_test {e} (Finset.singleton_subset_iff.mpr hET) (by simp) hM
  obtain ⟨g',hg'H,hg'U,hgw⟩ := missing_center_single_cover ed h τ σ t e v w hef T.τpos
    (T.σsmall.trans_lt (by norm_num)) (T.price_high e hET) T.inhabitedEdges ht hMiss hLT HT
  have hgB : g∈blockers ed (priceHigh h τ t) e :=
    Finset.mem_filter.mpr ⟨hb hgb,fun HD=>hge HD.symm⟩
  have HG : g=g' := Finset.mem_singleton.mp (hg'U ▸ hgB)
  have HI := approximate_insertion_loss_bound ed h t {e} T.inhabitedEdges (σ*τ) HT
  simp only [Finset.sum_singleton,Finset.singleton_biUnion] at HI
  have HB := weight_blockers_high_low ed h τ t e
  unfold loss at HB hW
  rw [hg'U,Finset.sum_singleton,← HG] at HB
  have Hf := Finset.single_le_sum (f:=h) (fun j _=>A.price_nonneg j) hfB
  have HS := hLeaves g hgb
  have Hpos := mul_nonneg A.σpos.le A.τpos.le
  nlinarith only [HI,HB,Hf,hW,hLT,HS,Hpos]

#print axioms gain_rejected_star_excludes_retained_client
end
end FKS
