import Suite.FKSSamplingReducedGap
import Mathlib.Data.Finset.Sort

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- A finite rational anchor scan, without enumerating cliques. -/
def samplingPlaneAnchor (ed : E→Finset V) (q : E→ℚ) (e : E) : Finset E :=
  Finset.univ.filter (fun f=>(ed f).card=(ed e).card ∧
    (ed e∩ed f).Nonempty ∧ 1/(2*((ed e).card:ℚ))≤q f)

def samplingPlaneAnchorCandidates (ed : E→Finset V) (q : E→ℚ) : Finset (Finset E) :=
  Finset.univ.image (samplingPlaneAnchor ed q)

theorem sampling_executable_plane_scan_card (ed : E→Finset V) (q : E→ℚ) :
    (samplingPlaneAnchorCandidates ed q).card≤Fintype.card E := by
  unfold samplingPlaneAnchorCandidates
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- Every eligible ordinary near plane is detected from each one of
its actual lines. Thus a single scan of line anchors suffices. -/
theorem sampling_executable_plane_scan_complete (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ)
    (hq : ∀ e,(q e:ℝ)=x e) (hx : Feasible ed x) (n : ℕ) (S : Finset E)
    (H : EligibleSamplingPlane ed x n S) :
    ∀ e∈S,samplingPlaneAnchor ed q e=S := by
  classical
  obtain ⟨hS,k,hkn,⟨P,hK⟩,hβ₀,hβ⟩ := H
  intro e he
  have hk : 2≤k := hK ▸ P.two_le
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk
  have hk₀ : (0:ℝ)<k := by linarith only [hkR]
  have heK : (ed e).card=k := (P.rank_exact ⟨e,he⟩).trans hK
  have hT : 1/(2*(k:ℝ)^2)≤1/(2*(k:ℝ)) := by
    apply div_le_div_of_nonneg_left one_pos.le (by positivity)
    nlinarith only [mul_nonneg hk₀.le (show 0≤(k:ℝ)-1 by linarith only [hkR])]
  have hA : (k:ℝ)*(rankFactor k-∑ j∈S,x j)<1/(2*(k:ℝ)) :=
    ((mul_le_mul_of_nonneg_left hβ hk₀.le).trans_lt (samplingEps_plane_scale hk hkn).1).trans_le hT
  rw [← actual_near_plane_detector ed x S k P hK hx e he hβ₀ hA]
  unfold samplingPlaneAnchor
  apply Finset.filter_congr
  intro f _
  rw [heK,← hq f]
  have HR : (((1/(2*(k:ℚ))):ℚ):ℝ)=1/(2*(k:ℝ)) := by push_cast; rfl
  rw [← HR]
  exact and_congr_right (fun _=>and_congr_right (fun _=>Rat.cast_le.symm))

theorem sampling_executable_plane_candidates_include_all_eligible (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ)
    (hq : ∀ e,(q e:ℝ)=x e) (hx : Feasible ed x) (n : ℕ) (S : Finset E)
    (H : EligibleSamplingPlane ed x n S) : S∈samplingPlaneAnchorCandidates ed q := by
  obtain ⟨e,he⟩ := H.1
  exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,sampling_executable_plane_scan_complete ed x q hq hx n S H e he⟩
end

#print axioms sampling_executable_plane_scan_complete
end FKS
