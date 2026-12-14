import Suite.FKSGroupGainSplitRemainder
import Suite.FKSGroupGainCleanLargeActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {label : E→E⊕E}

def RetainedStarCatalogue.gainPivotResidual
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E) (f : E) : ℝ :=
  if hf : Sum.inl f∈B.stars then B.gainLiveResidual keep t cover ⟨Sum.inl f,hf⟩ else 0

def RetainedStarCatalogue.gainComponentStars
    (B : RetainedStarCatalogue ed label) (a : Finset E) : Finset {c // c∈B.stars} :=
  Finset.univ.filter (fun u=>u.1∈a.image Sum.inl)

theorem RetainedStarCatalogue.gain_component_stars_sum
    (B : RetainedStarCatalogue ed label) (a : Finset E) (keep : E→Prop) (t : Finset E) (cover : E→E) :
    (∑ j∈B.gainComponentStars a,B.gainLiveResidual keep t cover j)=
      ∑ f∈a,B.gainPivotResidual keep t cover f := by
  classical
  let F (u : E⊕E) := if hu : u∈B.stars then B.gainLiveResidual keep t cover ⟨u,hu⟩ else 0
  change _=∑ f∈a,F (Sum.inl f)
  rw [← Finset.sum_image (f:=F) (fun _ _ _ _ H=>Sum.inl.inj H)]
  have HL : (∑ j∈B.gainComponentStars a,B.gainLiveResidual keep t cover j)
        = ∑ j : {c // c∈B.stars},if j.1∈a.image Sum.inl then F j.1 else 0 := by
    unfold RetainedStarCatalogue.gainComponentStars
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : j.1∈a.image Sum.inl
    · simp only [H,if_true,F,dif_pos j.2]
    · simp only [H,if_false]
  rw [HL]
  rw [← Finset.sum_subtype B.stars (fun _=>Iff.rfl)
    (fun u=>if u∈a.image Sum.inl then F u else 0),← Finset.sum_filter]
  rw [show B.stars.filter (fun u=>u∈a.image Sum.inl)=a.image Sum.inl∩B.stars by
    ext e; simp [and_comm]]
  apply Finset.sum_subset (Finset.inter_subset_left)
  intro u hu hnot
  have Hout : u∉B.stars := fun H=>hnot (Finset.mem_inter.mpr ⟨hu,H⟩)
  simp only [F,dif_neg Hout]

#print axioms RetainedStarCatalogue.gain_component_stars_sum
end
end FKS
