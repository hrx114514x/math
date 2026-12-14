import Suite.FKSGroupGainHighProjection
import Suite.FKSGroupGainClipEnergy

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_high_projection_blockerLoad (ed : E→Finset V) (H : Finset E)
    (z : E→ℝ) (e : {e : E // e∈H}) :
    gainBlockerLoad (fun f : {f : E // f∈H} => ed f.1)
      Finset.univ (fun f => z f.1) e = gainBlockerLoad ed H z e.1 := by
  classical
  unfold gainBlockerLoad blockers
  simp only [Finset.sum_filter]
  change (∑ f : {f : E // f∈H},(fun g => if ¬Disjoint (ed e.1) (ed g) then z g else 0) f.1)=_
  exact (Finset.sum_subtype H (p := fun g : E => g∈H) (fun _ => Iff.rfl) (fun g => if ¬Disjoint (ed e.1) (ed g) then z g else 0)).symm

theorem gain_high_projection_energy_D (ed : E→Finset V) (H : Finset E)
    (z w : E→ℝ) :
    let ed' (f : {f : E // f∈H}) := ed f.1
    let z' (f : {f : E // f∈H}) := z f.1
    let w' (f : {f : E // f∈H}) := w f.1
    gainHighEnergy ed' Finset.univ z'=gainHighEnergy ed H z ∧
      gainClipD ed' Finset.univ z' w'=gainClipD ed H z w := by
  classical
  dsimp only
  constructor
  · unfold gainHighEnergy
    simp_rw [gain_high_projection_blockerLoad ed H z]
    change (∑ e : {e : E // e∈H},(fun f => z f*(gainBlockerLoad ed H z f-1)) e.1)=_
    exact (Finset.sum_subtype H (p := fun g : E => g∈H) (fun _ => Iff.rfl) (fun g => z g*(gainBlockerLoad ed H z g-1))).symm
  · unfold gainClipD
    simp_rw [gain_high_projection_blockerLoad ed H z]
    change (∑ e : {e : E // e∈H},(fun f => (z f-w f)*(1+gainBlockerLoad ed H z f)) e.1)=_
    exact (Finset.sum_subtype H (p := fun g : E => g∈H) (fun _ => Iff.rfl) (fun g => (z g-w g)*(1+gainBlockerLoad ed H z g))).symm

#print axioms gain_high_projection_energy_D
end
end FKS
