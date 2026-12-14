import Suite.FKSGroupGainActualCleanRow
import Suite.FKSGroupGainDirtyActualCost
import Suite.FKSGroupGainSharedTieRow

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2250000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_reserved_catalogue_star_pivot {ed : E → Finset V} {label : E → E⊕E}
    {x : E → ℝ} {s : Finset E} {v₀ : V} {hx : Feasible ed x} {hcl : CliquePartition ed label}
    {hmin : ∀ e,2≤(ed e).card} {hi : Function.Injective ed}
    {l : E⊕E} (hl : l∈(gainReservedCatalogue ed label x s v₀ hx hcl hmin hi).stars) :
    l∈s.image Sum.inl := by
  unfold gainReservedCatalogue at hl
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
  exact Finset.mem_image.mpr ⟨f,(Finset.mem_filter.mp hf).1,rfl⟩

theorem RetainedStarCatalogue.gain_full_component_stars {ed : E → Finset V} {label : E → E⊕E}
    (B : RetainedStarCatalogue ed label) (s : Finset E)
    (hs : B.stars ⊆ s.image Sum.inl) :
    B.gainComponentStars s=Finset.univ := by
  ext j
  simp only [RetainedStarCatalogue.gainComponentStars,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  exact hs j.2

theorem gain_reserved_row_decomposition
    {ed : E → Finset V} {label : E → E⊕E} {I : Type} [Fintype I]
    (x : E → ℝ) (s : Finset E) (v₀ : V)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e,2≤(ed e).card) (hi : Function.Injective ed)
    (sample : I→Finset E) (keep : I→E→Prop) (exceptional : I→Bool)
    (cover : I→E→E) (t : I) (ht : exceptional t=false) :
    let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
    B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t=
      (∑ j : {z // z∈B.stars},B.gainLiveDropFee x (keep t) (sample t) j)+
      (∑ f∈s,B.gainPivotResidual (keep t) (sample t) (cover t) f) := by
  intro B
  rw [B.gain_indexed_remainder_split x sample keep exceptional cover t ht,Finset.sum_add_distrib]
  rw [← B.gain_component_stars_sum s (keep t) (sample t) (cover t)]
  rw [B.gain_full_component_stars s (fun _ hl=>gain_reserved_catalogue_star_pivot hl)]

theorem gain_price_high_sum_projection {M : Type} [AddCommMonoid M]
    (h : E → ℝ) (τ : ℝ) (s : Finset E)
    (F : GainHighLabelType h τ → M) :
    (∑ e∈gainHighProject (priceHigh h τ Finset.univ) s,F e)=
      ∑ e : ↥(priceHigh h τ s),F (gainHighLabelOfCut h τ s e) := by
  classical
  let q := gainHighLabelOfCut h τ s
  have hq : Function.Injective q := fun _ _ H=>Subtype.ext (congrArg (fun f : GainHighLabelType h τ=>f.1) H)
  have H : (Finset.univ : Finset ↥(priceHigh h τ s)).image q=
      gainHighProject (priceHigh h τ Finset.univ) s := by
    ext e
    rw [gainHighProject_mem]
    constructor
    · rintro he
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp f.2).1
    · intro he
      exact Finset.mem_image.mpr ⟨⟨e.1,Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp e.2).2⟩⟩,
        Finset.mem_univ _,rfl⟩
  rw [← H,Finset.sum_image (fun _ _ _ _ H=>hq H)]

theorem gain_actual_component_sum_partition {M : Type} [AddCommMonoid M]
    (ed : E → Finset V) (s t : Finset E) (F : ↥s⊕↥t → M) :
    (∑ C∈listedMatchingComponents ed s t, ∑ e∈actualComponentVertices ed s t C,F e)=∑ e,F e := by
  classical
  unfold listedMatchingComponents actualComponentVertices
  exact Finset.sum_fiberwise_of_maps_to (g:=linkComponentMk ed s t) (fun _ _=>Finset.mem_image_of_mem _ (Finset.mem_univ _)) F

#print axioms gain_reserved_row_decomposition
#print axioms gain_actual_component_sum_partition
end
end FKS
