import Suite.FKSGroupGainPlaneRows
import Suite.FKSSamplingPlaneActualRestore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2050000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainPlaneLineDemand (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ) (e : E) : ℝ :=
  edgeMass ed x e+(rankFactor k-∑ j∈S,x j)/(4*(k:ℝ)^4)

theorem gain_plane_restore_from_row_budgets
    (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (p : Finset E→ℝ) (hp : Law ed p)
    (hout : ∀ m,0<p m→Disjoint m S)
    (Heavy Light Free : Finset E→Prop) (pick : Finset E→↥S)
    (hd : ∀ j∈S,0≤gainPlaneLineDemand ed x S k j)
    (hH : ∀ m,Heavy m→planeLineAvailable ed m (pick m).1)
    (hL : ∀ m,Light m→(1/2:ℝ)≤
      ∑ j : ↥S,if planeLineAvailable ed m j.1 then gainPlaneLineDemand ed x S k j.1 else 0)
    (hF : ∀ m,Free m→∀ j∈S,planeLineAvailable ed m j)
    (hFdis : ∀ m,Free m→¬(Heavy m∨Light m))
    (hHeavy : ∀ j∈S,(∑ m,if Heavy m then p m else 0)≤gainPlaneLineDemand ed x S k j/2)
    (hLight : (∑ m,if Light m then p m else 0)≤1/4)
    (hTotal : (∑ j∈S,gainPlaneLineDemand ed x S k j) ≤
      ∑ m,if Heavy m∨Light m∨Free m then p m else 0) :
    ∃ r,Law ed r ∧ (∀ e∉S,marginal r e=marginal p e) ∧
      ∀ e∈S,marginal r e=gainPlaneLineDemand ed x S k e := by
  classical
  let d (j : ↥S) := gainPlaneLineDemand ed x S k j.1
  obtain ⟨Q,hQ,hQ₁,hQfit,hQE⟩ := gain_plane_allocate_rows p d Heavy Light Free
    (fun m j=>planeLineAvailable ed m j.1) pick hp.1 (fun j=>hd j.1 j.2)
    hH hL (fun m h j=>hF m h j.1 j.2) hFdis (fun j=>hHeavy j.1 j.2) hLight
    (by unfold d; rw [← Finset.sum_subtype S (fun _=>Iff.rfl)]; exact hTotal)
  obtain ⟨r,hr,hO,hS⟩ := plane_restore_assemble_law ed S p hp hout Q hQ hQ₁
    (fun m j _ H=>hQfit m j H) d hQE
  exact ⟨r,hr,hO,fun e he=>hS ⟨e,he⟩⟩

#print axioms gain_plane_restore_from_row_budgets
end
end FKS
