import Suite.FranklV22ThreeCopyCompactHull
import Suite.FranklV10ThreeCopyOptimizer
import Suite.FranklV10ShiftTensor

namespace FranklV22ThreeCopyConditionalOptimizer
open Set Finset FranklV22ThreeCopyCompactHull FranklV10ShiftTensor
open FranklV10MaskedCoarsen FranklV10Coupling
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def outcome (j : ℕ) (f : (Fin j→A)→B) (p : A→ℝ) : B→ℝ :=
  fiberMass univ (tensorMass p j) f

def liftedGraph (j : ℕ) (f : (Fin j→A)→B) : Set ((A→ℝ)×(B→ℝ)) :=
  (fun p => (p,outcome j f p)) '' stdSimplex ℝ A

def conditionalDomain (j : ℕ) (f : (Fin j→A)→B) (p : A→ℝ) :
    Set ((A→ℝ)×(B→ℝ)) :=
  convexHull ℝ (liftedGraph j f) ∩ {xy | xy.1=p}

theorem graph_compact (j : ℕ) (f : (Fin j→A)→B) : IsCompact (liftedGraph j f) := by
  unfold liftedGraph
  apply (isCompact_stdSimplex A).image
  apply continuous_id.prodMk
  apply continuous_pi
  intro b
  unfold outcome fiberMass tensorMass
  fun_prop

theorem domain_compact (j : ℕ) (f : (Fin j→A)→B) (p : A→ℝ) :
    IsCompact (conditionalDomain j f p) :=
  (compact_convexHull (graph_compact j f)).inter_right (isClosed_eq continuous_fst continuous_const)

/-- Exact fixed-arity conditional-iid maximum in THREE-COPY §1.
The domain is the convex hull of the joint (input law, iid output law)
graph, sliced at the prescribed barycenter. -/
theorem conditional_entropy_max (j : ℕ) (f : (Fin j→A)→B) (p : A→ℝ)
    (hp : p∈stdSimplex ℝ A) :
    ∃ xy∈conditionalDomain j f p,
      IsMaxOn (fun xy : (A→ℝ)×(B→ℝ) => categoricalEntropy xy.2) (conditionalDomain j f p) xy := by
  apply (domain_compact j f p).exists_isMaxOn
  · exact ⟨(p,outcome j f p),⟨subset_convexHull ℝ _ ⟨p,hp,rfl⟩,rfl⟩⟩
  · apply Continuous.continuousOn
    unfold categoricalEntropy
    apply continuous_finset_sum _
    intro b _
    exact entropyTerm_continuous.comp ((continuous_apply b).comp continuous_snd)

end
end FranklV22ThreeCopyConditionalOptimizer
#print axioms FranklV22ThreeCopyConditionalOptimizer.conditional_entropy_max
