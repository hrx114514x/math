import Suite.FKSCriticalHull

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainHighProject (H : Finset E) (s : Finset E) : Finset {e : E // e∈H} :=
  s.subtype (fun e => e∈H)

theorem gainHighProject_mem (H s : Finset E) (e : {e // e∈H}) :
    e∈gainHighProject H s↔e.1∈s := by
  simp [gainHighProject]

theorem gainHighProject_matching (ed : E→Finset V) (H s : Finset E) (hs : Matching ed s) :
    Matching (fun e : {e // e∈H} => ed e.1) (gainHighProject H s) := by
  intro e he f hf hneq
  exact hs e.1 (gainHighProject_mem H s e |>.mp he) f.1 (gainHighProject_mem H s f |>.mp hf)
    (fun h => hneq (Subtype.ext h))

/-- The high-label projection is an actual matching law. Projecting
does not silently change any individual high marginal. -/
theorem gain_high_projection_law (ed : E→Finset V) (H : Finset E)
    (p : Finset E→ℝ) (hp : Law ed p) :
    let q := pushWeights (gainHighProject H) p
    Law (fun e : {e // e∈H} => ed e.1) q ∧ ∀ e, marginal q e=marginal p e.1 := by
  dsimp only
  refine ⟨pushWeights_law _ (gainHighProject H) p hp.1 hp.2.1
    (fun s hs => gainHighProject_matching ed H s (hp.2.2 s hs)),?_⟩
  intro e
  rw [pushWeights_marginal]
  simp only [gainHighProject_mem,marginal]

theorem gain_pushWeights_expectation {I F : Type} [Fintype I] [DecidableEq F] [Fintype F]
    (sample : I→Finset F) (p : I→ℝ) (a : Finset F→ℝ) :
    (∑ s,pushWeights sample p s*a s)=∑ i,p i*a (sample i) := by
  classical
  unfold pushWeights
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem gain_high_projection_pair_expectation (H : Finset E) (p : Finset E→ℝ)
    (cost : Finset {e // e∈H}→Finset {e // e∈H}→ℝ) :
    let q := pushWeights (gainHighProject H) p
    (∑ s,q s*(∑ t,q t*cost s t)) =
      ∑ s,p s*(∑ t,p t*cost (gainHighProject H s) (gainHighProject H t)) := by
  dsimp only
  rw [gain_pushWeights_expectation]
  apply Finset.sum_congr rfl
  intro s _
  rw [gain_pushWeights_expectation]

#print axioms gain_high_projection_law
#print axioms gain_high_projection_pair_expectation
end
end FKS
