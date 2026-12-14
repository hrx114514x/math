import Suite.FKSSamplingPlaneExecutableBase
import Suite.FKSSamplingExecutableSupport
import Suite.FKSSamplingBlockerMass
import Suite.FKSSamplingActualIteration

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- The actual rational classifier inherits the two literal
geometric mass bounds, with no assumed numerical oracle. -/
theorem sampling_plane_executable_mass_budgets (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (L : List (SamplingAtom E)) (hp : SamplingListProbability ed L)
    (hOutside : ∀ a∈L,Disjoint a.2 S)
    (hUnique : ∀ a∈L,0<a.1→(planeTouchSet ed S a.2).card≤1)
    (hMass : ∀ e∉S,(listSampleMarginal e L:ℝ)=edgeMass ed x e) :
    let β := rankFactor k-∑ j∈S,x j
    (samplingPlanePartialMass ed S L:ℝ)≤(k:ℝ)*β ∧
    (samplingPlaneFullMass ed S L:ℝ)≤discount k*β := by
  classical
  intro β
  let p := actualSamplingListLaw L
  have hLaw := actual_sampling_list_is_law ed L hp.1 hp.2
  have hWeights (a : SamplingAtom E) (ha : a∈L) : 0≤a.1 := (hp.1 a ha).1
  have hMem (m : Finset E) (hm : 0<p m) : ∃ a∈L,0<a.1 ∧ a.2=m := by
    have H : 0<finiteSamplingListWeight m L := by
      change (0:ℝ)<(finiteSamplingListWeight m L:ℝ) at hm
      exact_mod_cast hm
    exact (sampling_positive_list_weight_iff L hWeights m).mp H
  have hOut (m : Finset E) (hm : 0<p m) : Disjoint m S := by
    obtain ⟨a,ha,hp,h⟩ := hMem m hm
    exact h ▸ hOutside a ha
  have hU (m : Finset E) (hm : 0<p m) : (planeTouchSet ed S m).card≤1 := by
    obtain ⟨a,ha,hp,h⟩ := hMem m hm
    exact h ▸ hUnique a ha hp
  have hActual (e : E) (he : e∉S) : FKS.marginal p e=edgeMass ed x e :=
    (actual_sampling_list_law_marginal L e).trans (hMass e he)
  have hGeom := plane_blocker_mass_budget ed x S k hx hne P hK
  refine ⟨?_,?_⟩
  · let U := (Finset.univ : Finset E).filter (fun e=>e∉S ∧ planeTouches ed S e)
    have HH := event_bound_from_matching_marginals p hLaw.1 U (samplingPlanePartBlocked ed S)
      (by
        intro m hm H
        have hn : planeAvail ed S m≠S := (sampling_plane_available_eq ed S m) ▸ H.1
        obtain ⟨e,he,hT⟩ := not_all_plane_lines_has_touch ed S m hn
        have heS : e∉S := fun h=>Finset.disjoint_left.mp (hOut m hm) he h
        exact ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heS,hT⟩⟩)
    have HE : (∑ e∈U,FKS.marginal p e)=∑ e∈U,edgeMass ed x e :=
      Finset.sum_congr rfl (fun e he=>hActual e (Finset.mem_filter.mp he).2.1)
    rw [HE] at HH
    unfold samplingPlanePartialMass
    rw [sampling_list_event_real_exact]
    exact HH.trans hGeom.1
  · let U := (Finset.univ : Finset E).filter (fun e=>e∉S ∧ entirePlaneBlocker ed S e)
    have HH := event_bound_from_matching_marginals p hLaw.1 U (samplingPlaneFullyBlocked ed S)
      (by
        intro m hm H
        have hn : ¬(planeAvail ed S m).Nonempty := (sampling_plane_available_eq ed S m) ▸ H
        obtain ⟨e,he,hT⟩ := no_plane_line_has_blocker ed S m hS (hU m hm) hn
        have heS : e∉S := fun h=>Finset.disjoint_left.mp (hOut m hm) he h
        exact ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heS,hT⟩⟩)
    have HE : (∑ e∈U,FKS.marginal p e)=∑ e∈U,edgeMass ed x e :=
      Finset.sum_congr rfl (fun e he=>hActual e (Finset.mem_filter.mp he).2.1)
    rw [HE] at HH
    unfold samplingPlaneFullMass
    rw [sampling_list_event_real_exact]
    exact HH.trans hGeom.2
end

#print axioms sampling_plane_executable_mass_budgets
end FKS
