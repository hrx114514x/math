import Suite.FKSSamplingTolerantCliques
import Suite.FKSGroupGraph

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingRemovedLow (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s b : Finset E) : Finset E :=
  b.biUnion (blockers ed (priceLow h τ s))

def samplingFlip (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s a b : Finset E) : Finset E :=
  (s \ (a ∪ samplingRemovedLow ed h τ s b)) ∪ b

theorem sampling_flip_kept_no_block (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s a b : Finset E)
    (hcl : b.biUnion (blockers ed (priceHigh h τ s))⊆a)
    (u v : E) (hu : u∈s \ (a∪samplingRemovedLow ed h τ s b)) (hv : v∈b) :
    Disjoint (ed u) (ed v) := by
  classical
  by_contra H
  have hus := (Finset.mem_sdiff.mp hu).1
  have hno := (Finset.mem_sdiff.mp hu).2
  by_cases hH : τ≤h u
  · exact hno (Finset.mem_union_left _ (hcl (Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hus,hH⟩,fun h => H h.symm⟩⟩)))
  · exact hno (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hus,lt_of_not_ge hH⟩,fun h => H h.symm⟩⟩))

theorem samplingFlip_is_matching (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s a b : Finset E) (hs : Matching ed s) (hb : Matching ed b)
    (hcl : b.biUnion (blockers ed (priceHigh h τ s))⊆a) :
    Matching ed (samplingFlip ed h τ s a b) := by
  intro u hu v hv hne
  rcases Finset.mem_union.mp hu with hU|hU <;> rcases Finset.mem_union.mp hv with hV|hV
  · exact hs u (Finset.mem_sdiff.mp hU).1 v (Finset.mem_sdiff.mp hV).1 hne
  · exact sampling_flip_kept_no_block ed h τ s a b hcl u v hU hV
  · exact (sampling_flip_kept_no_block ed h τ s a b hcl v u hV hU).symm
  · exact hb u hU v hV hne

theorem samplingFlip_price_eq (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s a b : Finset E) (hne : ∀ e,(ed e).Nonempty) (ha : a⊆priceHigh h τ s)
    (hcl : b.biUnion (blockers ed (priceHigh h τ s))⊆a) :
    (∑ u∈samplingFlip ed h τ s a b,h u) =
      (∑ u∈s,h u)-(∑ u∈a,h u)-(∑ u∈samplingRemovedLow ed h τ s b,h u)+(∑ u∈b,h u) := by
  classical
  let L := samplingRemovedLow ed h τ s b
  let R := a∪L
  have hR : R⊆s := by
    intro u hu
    rcases Finset.mem_union.mp hu with hU|hU
    · exact (Finset.mem_filter.mp (ha hU)).1
    · obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hU
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have hDis : Disjoint a L := by
    apply Finset.disjoint_left.mpr
    intro u ha' hL
    have hH := (Finset.mem_filter.mp (ha ha')).2
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hL
    have hlow := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    exact (not_lt_of_ge hH) hlow
  have hD : Disjoint (s \ R) b := by
    apply Finset.disjoint_left.mpr
    intro u hu hb
    obtain ⟨v,hv⟩ := hne u
    have H := sampling_flip_kept_no_block ed h τ s a b hcl u u hu hb
    exact (Finset.disjoint_left.mp H) hv hv
  unfold samplingFlip
  change (∑ u∈(s \ R)∪b,h u)=_
  rw [Finset.sum_union hD]
  have H := Finset.sum_sdiff hR (f:=h)
  change (∑ u∈s \ R,h u)+(∑ u∈a∪L,h u)=∑ u∈s,h u at H
  rw [Finset.sum_union hDis] at H
  linarith only [H]

theorem sampling_flip_low_price_budget (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s b : Finset E) (hp : ∀ e,0≤h e) :
    (∑ u∈samplingRemovedLow ed h τ s b,h u)≤∑ u∈b,lowInterference ed h τ s u :=
  sum_biUnion_le_nonneg b (blockers ed (priceLow h τ s)) h hp

theorem clean_flip_price_balance (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s t a b : Finset E) (hne : ∀ e,(ed e).Nonempty) (hp : ∀ e,0≤h e)
    (ha : a⊆priceHigh h τ s) (hb : b⊆priceHigh h τ t)
    (hC₁ : b.biUnion (blockers ed (priceHigh h τ s))⊆a)
    (hC₂ : a.biUnion (blockers ed (priceHigh h τ t))⊆b)
    (hClean : (∑ u∈b,lowInterference ed h τ s u)+(∑ v∈a,lowInterference ed h τ t v)≤σ*τ)
    (hTest₁ : (∑ u∈samplingFlip ed h τ s a b,h u)≤(∑ u∈s,h u)+σ*τ)
    (hTest₂ : (∑ u∈samplingFlip ed h τ t b a,h u)≤(∑ u∈t,h u)+σ*τ) :
    (∑ u∈b,h u)-(∑ u∈a,h u)≤2*σ*τ ∧
      (∑ u∈a,h u)-(∑ u∈b,h u)≤2*σ*τ := by
  have H1 := samplingFlip_price_eq ed h τ s a b hne ha hC₁
  have H2 := samplingFlip_price_eq ed h τ t b a hne hb hC₂
  have HL1 := sampling_flip_low_price_budget ed h τ s b hp
  have HL2 := sampling_flip_low_price_budget ed h τ t a hp
  have hN1 : 0≤∑ u∈b,lowInterference ed h τ s u :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun e _ => hp e))
  have hN2 : 0≤∑ v∈a,lowInterference ed h τ t v :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun e _ => hp e))
  constructor <;> linarith only [H1,H2,HL1,HL2,hClean,hTest₁,hTest₂,hN1,hN2]

#print axioms samplingFlip_is_matching
#print axioms clean_flip_price_balance
end
end FKS
