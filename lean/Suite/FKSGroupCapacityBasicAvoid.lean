import Suite.FKSGroupCapacityBasicReduction
import Suite.FKSGroupCapacityMatchingUnit
import Suite.FKSGroupCapacityAvoidPoint
import Suite.FKSGroupCapacityRestrictionSample
import Suite.FKSEqualityAllPositivePlanes

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- A basic capacity optimum can be realized by an optimal labelled
selection with no nonsingleton incident to any prescribed point. Its
value-one singleton labels are exactly the selected singleton labels. -/
theorem capacity_basic_optimum_avoids_nonsingletons
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hw : ∀ e,0<w e)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) (v : V) :
    let forced := capacityForcedOutside (fun e => 0<x e ∧ 2≤(ed e).card) x
    ∃ m, CapacityMatching ed b m ∧
      capacityPrice w m=(∑ e,w e*(discount (ed e).card*x e)) ∧
      forced⊆m ∧ ∀ e∈m,e∉forced→2≤(ed e).card ∧ v∉ed e := by
  classical
  have hx : CapacityFeasible ed b x := H.1
  let P (e : E) := 0<x e ∧ 2≤(ed e).card
  let E' := {e // P e}
  let ed' (e : E') := ed e.1
  let x' (e : E') := x e.1
  let w' (e : E') := w e.1
  let forced := capacityForcedOutside P x
  let b' (v : V) := b v-projectedDegree ed forced v
  have hbi (e : E) (he : ¬P e) : x e=0 ∨ x e=1 := by
    by_cases hpos : 0<x e
    · have hsmall : ¬2≤(ed e).card := fun h => he ⟨hpos,h⟩
      have hCard : (ed e).card=1 := by have := (hne e).card_pos; omega
      obtain ⟨z,hEV⟩ := Finset.card_eq_one.mp hCard
      exact capacity_basic_support_singleton_integral ed b x w hne H hs e z hEV (hw e)
    · exact Or.inl (le_antisymm (le_of_not_gt hpos) (hx.1 e).1)
  have h1 (e : E) (he : e∈forced) : (ed e).card=1 := by
    obtain ⟨_,hP,hX⟩ := Finset.mem_filter.mp he
    have hsmall : ¬2≤(ed e).card := fun q => hP ⟨by rw [hX]; norm_num,q⟩
    have hpos := (hne e).card_pos
    omega
  have hf := capacity_forced_outside_feasible ed b P x hx hbi
  have hE := capacity_restricted_extreme ed b P x H hbi
  have hSP := capacity_restricted_supporting_price ed b P x w hbi h1 hf hs
  have hU (e : E') (z : V) (hz : z∈ed' e) : b' z=1 :=
    capacity_basic_unit_after_singletons ed b x w hne hw H hs e.1 z e.2.1 e.2.2 hz
  have hF : Feasible ed' x' := capacity_feasible_to_unit ed' b' hU x' hE.1
  let M' := ∑ e : E',w' e*(discount (ed' e).card*x' e)
  have hB (m : Finset E') (hm : Matching ed' m) : matchingScore w' m≤M' :=
    hSP m (capacity_matching_of_unit_matching ed' b' hU m hm)
  have hface : x'∈optimalFracFace ed' w' M' := by
    refine ⟨hF,?_⟩
    change adjustedPrice ed' w' x'=M'
    rw [adjustedPrice_eval]
    rfl
  have hG := positive_nonsingleton_optimum_planes ed' x' w' M' (fun e => e.2.2)
    (fun e => e.2.1) (fun e => hw e.1) hB hface
  obtain ⟨p,hp,hY⟩ := general_nonuniform_FKS ed' (fun e => hne e.1) x' hF
  have hpExists : ∃ m,0<p m := by
    by_contra! HS
    have Hz (m : Finset E') : p m=0 := le_antisymm (HS m) (hp.1 m)
    have Hn := hp.2.1
    simp [Hz] at Hn
  obtain ⟨m,hm⟩ := hpExists
  have hM : objective w' (marginal p)=M' := by
    simp only [objective,hY,edgeMass,M']
  have hS' := law_score_equal_on_support ed' w' M' p hp hB hM m hm
  obtain ⟨n,hn,hnV,hnPrice⟩ := price_optimal_matching_avoids_plane_point
    ed' x' w' m (hp.2.2 m hm) hG v
  let M := (n.image Subtype.val)∪forced
  have HM := capacity_restricted_subfamily_legal ed b P x hf n (capacity_matching_of_unit_matching ed' b' hU n hn)
  refine ⟨M,HM,?_,Finset.subset_union_right,?_⟩
  · rw [capacity_restricted_subfamily_score P x w n,
      capacity_restriction_weighted_price_eq ed P x w hbi h1]
    change matchingScore w' n+_ =M'+_
    rw [hnPrice,hS']
  · intro e he heF
    have Himg : e∈n.image Subtype.val := (Finset.mem_union.mp he).resolve_right heF
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp Himg
    exact ⟨f.2.2,hnV f hf⟩

#print axioms capacity_basic_optimum_avoids_nonsingletons
end
end FKS
