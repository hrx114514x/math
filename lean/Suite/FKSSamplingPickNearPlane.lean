import Suite.FKSSamplingExecutablePlaneDecision

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingGoodAnchor (ed : E→Finset V) (q : E→ℚ) (n : ℕ) : Finset E :=
  Finset.univ.filter (fun e=>samplingEligibleAtRank ed q (samplingPlaneAnchor ed q e) (ed e).card n)

/-- Deterministically pick an eligible near plane by scanning all
original anchors in their given order. At most one candidate per
edge is tested; the test uses just finite incidence and rationals. -/
def samplingPickNearPlane (ed : E→Finset V) (q : E→ℚ) (n : ℕ) : Option (Finset E) :=
  let A := samplingGoodAnchor ed q n
  if H : A.Nonempty then some (samplingPlaneAnchor ed q (A.min' H)) else none

theorem sampling_pick_near_plane_correct (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ)
    (hq : ∀ e,(q e:ℝ)=x e) (hx : Feasible ed x) (n : ℕ) :
    match samplingPickNearPlane ed q n with
    | none => ¬∃ S,EligibleSamplingPlane ed x n S
    | some S => EligibleSamplingPlane ed x n S := by
  classical
  let A := samplingGoodAnchor ed q n
  change match (if H : A.Nonempty then some (samplingPlaneAnchor ed q (A.min' H)) else none) with
    | none => ¬∃ S,EligibleSamplingPlane ed x n S
    | some S => EligibleSamplingPlane ed x n S
  by_cases hA : A.Nonempty
  · rw [dif_pos hA]
    let e := A.min' hA
    have hE : e∈A := Finset.min'_mem A hA
    have H : samplingEligibleAtRank ed q (samplingPlaneAnchor ed q e) (ed e).card n :=
      (Finset.mem_filter.mp hE).2
    obtain ⟨hS,hkn,hP,hβ0,hβ1⟩ :=
      (sampling_eligible_at_rank_sound ed x q hq (samplingPlaneAnchor ed q e) (ed e).card n).mp H
    exact ⟨hS,(ed e).card,hkn,hP,hβ0,hβ1⟩
  · rw [dif_neg hA]
    rintro ⟨S,hs⟩
    obtain ⟨e,he⟩ := hs.1
    have hEq := sampling_executable_plane_scan_complete ed x q hq hx n S hs e he
    obtain ⟨hS,k,hkn,⟨P,hK⟩,hβ0,hβ1⟩ := hs
    have heK : (ed e).card=k := (P.rank_exact ⟨e,he⟩).trans hK
    have H : samplingEligibleAtRank ed q (samplingPlaneAnchor ed q e) (ed e).card n := by
      rw [hEq,heK]
      exact (sampling_eligible_at_rank_sound ed x q hq S k n).mpr ⟨hS,hkn,⟨P,hK⟩,hβ0,hβ1⟩
    exact hA ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
end

#print axioms sampling_pick_near_plane_correct
end FKS
