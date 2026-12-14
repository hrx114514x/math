import Suite.FKSSamplingExecutableReachability
import Suite.FKSGroupGraphSum

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false

section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

instance matchingLinkFiniteDecidable (ed : E→Finset V) (s t : Finset E) :
    DecidableRel (matchingLinkAdj ed s t) := by
  intro a b
  cases a <;> cases b <;> unfold matchingLinkAdj <;> infer_instance

def samplingReachComponent (ed : E→Finset V) (s t : Finset E)
    (root : ↥s ⊕ ↥t) : Finset (↥s ⊕ ↥t) :=
  samplingGraphReach (matchingLinkAdj ed s t) root (s.card+t.card)

def samplingReachLeft (ed : E→Finset V) (s t : Finset E) (root : ↥s ⊕ ↥t) : Finset E :=
  ((s.attach).filter (fun e=>Sum.inl e∈samplingReachComponent ed s t root)).image Subtype.val

def samplingReachRight (ed : E→Finset V) (s t : Finset E) (root : ↥s ⊕ ↥t) : Finset E :=
  ((t.attach).filter (fun e=>Sum.inr e∈samplingReachComponent ed s t root)).image Subtype.val

theorem sampling_reachable_component_tag (ed : E→Finset V) (s t : Finset E)
    (a b : ↥s ⊕ ↥t) :
    b∈samplingReachComponent ed s t a ↔
      linkComponentMk ed s t b=linkComponentMk ed s t a := by
  have hCard : Fintype.card (↥s⊕↥t)=s.card+t.card := by simp
  unfold samplingReachComponent
  rw [← hCard,← sampled_graph_eqvgen_iff _ (matchingLinkAdj_symmetric ed s t),linkComponentMk_eq_iff]
  exact ⟨fun h=>h.symm,fun h=>h.symm⟩

theorem sampling_executable_left_exact (ed : E→Finset V) (s t : Finset E) (a : ↥s ⊕ ↥t) :
    samplingReachLeft ed s t a=leftMatchingComponent ed s t (linkComponentMk ed s t a) := by
  classical
  unfold samplingReachLeft leftMatchingComponent
  congr 1
  exact Finset.filter_congr fun e _=>sampling_reachable_component_tag ed s t a (Sum.inl e)

theorem sampling_executable_right_exact (ed : E→Finset V) (s t : Finset E) (a : ↥s ⊕ ↥t) :
    samplingReachRight ed s t a=rightMatchingComponent ed s t (linkComponentMk ed s t a) := by
  classical
  unfold samplingReachRight rightMatchingComponent
  congr 1
  exact Finset.filter_congr fun e _=>sampling_reachable_component_tag ed s t a (Sum.inr e)
end

#print axioms sampling_executable_left_exact
#print axioms sampling_executable_right_exact
end FKS
