import Suite.FKSGroupGainRowDecompose
import Suite.FKSGroupGainStarActualTerminal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainActualComponentReserve (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) : ℝ :=
  ∑ k∈actualComponentLinks ed a b C,(99/100)*
    gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1.1 k.2.1

theorem gain_actual_reserve_partition (ed : E → Finset V) (a b : Finset E) :
    (∑ C∈listedMatchingComponents ed a b,gainActualComponentReserve ed a b C)=
      ∑ e : ↥a,∑ f : ↥b,(99/100)*gainLinkReserve ed Finset.univ
        (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) e.1 f.1 := by
  classical
  let R (p : ↥a × ↥b) : ℝ := (99/100)*gainLinkReserve ed Finset.univ
      (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) p.1.1 p.2.1
  change (∑ C∈listedMatchingComponents ed a b,∑ p∈actualComponentLinks ed a b C,R p)=∑ e : ↥a,∑ f : ↥b,R (e,f)
  unfold listedMatchingComponents actualComponentLinks
  have HF := Finset.sum_fiberwise_of_maps_to (s:=taggedMatchingLinks ed a b)
    (g:=fun p : ↥a × ↥b=>linkComponentMk ed a b (Sum.inl p.1))
    (t:=Finset.univ.image (linkComponentMk ed a b))
    (fun p _=>Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl p.1))) R
  rw [HF]
  rw [taggedMatchingLinks,Finset.sum_filter,← Fintype.sum_prod_type (f:=R)]
  apply Finset.sum_congr rfl
  rintro ⟨e,f⟩ _
  by_cases H : matchingLinkAdj ed a b (Sum.inl e) (Sum.inr f)
  · simp only [H,if_true,R]
  · simp only [H,if_false]
    have HD : Disjoint (ed e.1) (ed f.1) := by
      by_contra HN
      exact H (Finset.not_disjoint_iff_nonempty_inter.mp HN)
    simp [R,gainLinkReserve,HD]

theorem gain_actual_reserve_expectation (ed : E → Finset V) (h : E → ℝ) (τ : ℝ) (p : Finset E → ℝ) :
    let H := priceHigh h τ Finset.univ
    let ed' (e : GainHighLabelType h τ) := ed e.1
    gainSampledStaticReserve ed' (pushWeights (gainHighProject H) p)=
      independentMean p (fun s t=>∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
        gainActualComponentReserve ed (priceHigh h τ s) (priceHigh h τ t) C) := by
  classical
  intro H ed'
  let R (e f : GainHighLabelType h τ) : ℝ := (99/100)*gainLinkReserve ed' Finset.univ
       (fun e f=>gainStaticRankReserve (ed' e).card (ed' f).card) e f
  let Z (s t : Finset (GainHighLabelType h τ)) := ∑ e∈s,∑ f∈t,R e f
  change (∑ s,∑ t,pushWeights (gainHighProject H) p s*pushWeights (gainHighProject H) p t*Z s t)=_
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [gain_high_projection_pair_expectation H p Z]
  unfold independentMean
  simp_rw [mul_assoc,← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  unfold Z
  rw [gain_price_high_sum_projection, gain_actual_reserve_partition]
  apply Finset.sum_congr rfl
  intro e _
  rw [gain_price_high_sum_projection]
  apply Finset.sum_congr rfl
  intro f _
  simp [R,ed',gainLinkReserve,gainHighLabelOfCut,Subtype.ext_iff]

theorem gain_actual_component_reserve_image (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    gainActualComponentReserve edges s t C =
      gainComponentStaticReserve edges (leftMatchingComponent edges s t C)
        (rightMatchingComponent edges s t C) := by
  classical
  let m : ((↥s) × (↥t)) → E × E := fun p => (p.1.1,p.2.1)
  have hi : Function.Injective m := by
    intro p q H
    exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H))
  have HE : (actualComponentLinks edges s t C).image m=
      componentLinks edges (leftMatchingComponent edges s t C) (rightMatchingComponent edges s t C) := by
    ext p
    constructor
    · intro hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hleft,hright⟩ := actualComponentLinks_endpoints edges s t C e he
      have HL := (Finset.mem_filter.mp hleft).2
      have HR := (Finset.mem_filter.mp hright).2
      have HE : matchingLinkAdj edges s t (.inl e.1) (.inr e.2) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_leftMatchingComponent edges s t C _).mpr ⟨e.1.2,HL⟩,
         (mem_rightMatchingComponent edges s t C _).mpr ⟨e.2.2,HR⟩⟩,HE⟩
    · intro hp
      obtain ⟨hside,H⟩ := Finset.mem_filter.mp hp
      obtain ⟨hL,hR⟩ := Finset.mem_product.mp hside
      obtain ⟨hs,hsC⟩ := (mem_leftMatchingComponent edges s t C p.1).mp hL
      obtain ⟨ht,htC⟩ := (mem_rightMatchingComponent edges s t C p.2).mp hR
      exact Finset.mem_image.mpr ⟨(⟨p.1,hs⟩,⟨p.2,ht⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,hsC⟩,rfl⟩

  unfold gainActualComponentReserve gainComponentStaticReserve
  rw [← HE, Finset.sum_image (fun _ _ _ _ H=>hi H)]

#print axioms gain_actual_reserve_expectation
#print axioms gain_actual_component_reserve_image
end
end FKS
