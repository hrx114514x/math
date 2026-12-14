import Suite.FKSEqualityUniformRegular
import Suite.FKSEqualityPlaneIncidence

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Basic intersecting uniform families with fractional size > k-1
are the actual incidence planes used in the equality branch. The
rank-two triangle is included. -/
theorem basic_uniform_has_projective_incidence
    (ed : E → Finset V) (x : E → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hEd : ∀ e, (ed e).card=k)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hext : x ∈ (fracSet ed).extremePoints ℝ) (hpos : ∀ e, 0 < x e)
    (hbig : (k:ℝ)-1 < ∑ e,x e) :
    (∀ e, x e = 1/(k:ℝ)) ∧ Fintype.card E = k*(k-1)+1 ∧
    (usedVertices ed).card = k*(k-1)+1 ∧
    (∀ e f, e ≠ f → (ed e ∩ ed f).card=1) ∧
    (∀ v, v ∈ usedVertices ed → (vertexRow ed v).card=k ∧
      MatroidBounds.rankLoad x (vertexRow ed v)=1) ∧
    (∀ v w, v ∈ usedVertices ed → w ∈ usedVertices ed → v ≠ w →
      ∃! e, v ∈ ed e ∧ w ∈ ed e) := by
  classical
  obtain ⟨hx,hCard,hReg⟩ := uniform_intersecting_basic_regular ed x k hk hEd hcl hext hpos hbig
  obtain ⟨hNum,hInt⟩ := regular_uniform_plane_line_count ed x k hk hEd hcl hx hbig
    (fun v hv => (hReg v hv).1)
  have hT : (usedVertices ed).card = Fintype.card {v : V //
      MatroidBounds.rankLoad x (vertexRow ed v)=1} := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    constructor
    · intro hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hReg v
        ((vertexRow_nonempty_iff_used ed v).mpr hv)).2⟩
    · intro hv
      have hX := (Finset.mem_filter.mp hv).2
      apply (vertexRow_nonempty_iff_used ed v).mp
      by_contra H
      rw [Finset.not_nonempty_iff_eq_empty.mp H] at hX
      simp [MatroidBounds.rankLoad] at hX
  have hU := hT.trans (hCard.trans hNum)
  have hD (v : V) (hv : v ∈ usedVertices ed) := hReg v ((vertexRow_nonempty_iff_used ed v).mpr hv)
  exact ⟨hx,hNum,hU,hInt,hD,degree_design_has_unique_line ed k hEd hInt
    (fun v hv => (hD v hv).1) hU⟩

#print axioms basic_uniform_has_projective_incidence
end
end FKS
