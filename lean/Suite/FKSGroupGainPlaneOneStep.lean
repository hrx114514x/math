import Suite.FKSGroupGainPlaneActualRestore
import Suite.FKSSamplingPlaneContractLift

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_one_contraction_restore (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hβ0 : 0≤rankFactor k-∑ e∈S,x e) (hβ : rankFactor k-∑ e∈S,x e≤(64/10^6)/(k:ℝ))
    (hr : ∀ e∉S,2≤(ed e).card)
    (p : Finset {e : E // e∉S}→ℝ) (hp : Law (fun e=>contractPlaneEdge ed S e.1) p)
    (hMarg : ∀ e : {e : E // e∉S},
      gainRankCoefficient (contractPlaneEdge ed S e.1).card*x e.1≤marginal p e) :
    ∃ r,Law ed r ∧ (∀ e∉S,marginal r e=gainRankCoefficient (ed e).card*x e) ∧
      ∀ e∈S,marginal r e=gainPlaneLineDemand ed x S k e := by
  classical
  let y (e : {e : E // e∉S}) := gainRankCoefficient (ed e.1).card*x e.1
  have Hy (e : {e : E // e∉S}) : 0≤y e ∧ y e≤marginal p e := by
    constructor
    · exact mul_nonneg (gain_rank_coefficient_nonnegative ((he e.1).card_pos)) (hx.1 e.1)
    · exact (mul_le_mul_of_nonneg_right (gain_rank_coefficient_antitone
        ((contractPlaneEdge_nonempty ed S e.1 (he e.1)).card_pos)
        (contractPlaneEdge_card_le ed S e.1)) (hx.1 e.1)).trans (hMarg e)
  obtain ⟨q,hq,hqY⟩ := matching_law_thin_to_targets _ p hp y Hy
  obtain ⟨r,hr',hR,hU⟩ := contractPlane_law_lifts ed S q hq
  have hM (e : E) (he : e∉S) : marginal r e=gainRankCoefficient (ed e).card*x e :=
    (hR ⟨e,he⟩).trans (hqY ⟨e,he⟩)
  obtain ⟨L,hL,hO,hS⟩ := gain_actual_one_plane_restore ed x S k P hK hx hi hβ0 hβ hr r hr'
    (fun m h=>(hU m h).1) (fun m h=>(hU m h).2) (fun e he=>(hM e he).le)
  exact ⟨L,hL,fun e he=>(hO e he).trans (hM e he),hS⟩

theorem gain_one_contraction_restore_selected_targets (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hβ0 : 0≤rankFactor k-∑ e∈S,x e) (hβ : rankFactor k-∑ e∈S,x e≤(64/10^6)/(k:ℝ))
    (hr : ∀ e∉S,2≤(ed e).card)
    (y₀ : E→ℝ) (hy₀ : ∀ e∉S,0≤y₀ e ∧ y₀ e≤gainRankCoefficient (ed e).card*x e)
    (p : Finset {e : E // e∉S}→ℝ) (hp : Law (fun e=>contractPlaneEdge ed S e.1) p)
    (hMarg : ∀ e : {e : E // e∉S},
      y₀ e.1≤marginal p e) :
    ∃ r,Law ed r ∧ (∀ e∉S,marginal r e=y₀ e) ∧
      ∀ e∈S,marginal r e=gainPlaneLineDemand ed x S k e := by
  classical
  let y (e : {e : E // e∉S}) := y₀ e.1
  have Hy (e : {e : E // e∉S}) : 0≤y e ∧ y e≤marginal p e :=
    ⟨(hy₀ e.1 e.2).1,hMarg e⟩
  obtain ⟨q,hq,hqY⟩ := matching_law_thin_to_targets _ p hp y Hy
  obtain ⟨r,hr',hR,hU⟩ := contractPlane_law_lifts ed S q hq
  have hM (e : E) (he : e∉S) : marginal r e=y₀ e :=
    (hR ⟨e,he⟩).trans (hqY ⟨e,he⟩)
  obtain ⟨L,hL,hO,hS⟩ := gain_actual_one_plane_restore ed x S k P hK hx hi hβ0 hβ hr r hr'
    (fun m h=>(hU m h).1) (fun m h=>(hU m h).2) (fun e he=>(hM e he).trans_le (hy₀ e he).2)
  exact ⟨L,hL,fun e he=>(hO e he).trans (hM e he),hS⟩

#print axioms gain_one_contraction_restore
#print axioms gain_one_contraction_restore_selected_targets
end
end FKS
