import Suite.FKSSamplingReducedGap
import Suite.FKSSamplingPlaneContractLift

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

/-- Exact-law solver required only on actual reduced basic positive
    instances with the manuscript's uniform clique gap. -/
def ReducedSamplingSolver (n : ℕ) : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (ed : E→Finset V) (x : E→ℝ),
    Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
    x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → HasReducedSamplingGap ed x n →
    ∃ p, Law ed p ∧ ∀ e,marginal p e=edgeMass ed x e

theorem exact_basic_sampling_from_reduced_gap (n : ℕ) (hn : 2≤n)
    (solve : ReducedSamplingSolver n) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E],
    Fintype.card E=m → ∀ (ed : E→Finset V) (x : E→ℝ),
    Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
    x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) →
    ∃ p, Law ed p ∧ ∀ e,marginal p e=edgeMass ed x e := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E dv de fv fe hm ed x hN hr hx hp
    by_cases H : ∃ S,EligibleSamplingPlane ed x n S
    · obtain ⟨S,hS,k,hkN,⟨P,hK⟩,hβ0,hβ⟩ := H
      let X := {e : E // e∉S}
      let ed' (e : X) := contractPlaneEdge ed S e.val
      let x' (e : X) := x e.val
      have hk : 2≤k := hK ▸ P.two_le
      have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have H := (hr e).1; omega)
      let β := rankFactor k-∑ e∈S,x e
      have hPos : (0:ℝ)≤k := by positivity
      have H := (mul_le_mul_of_nonneg_left hβ hPos).trans_lt (samplingEps_plane_scale hk hkN).1
      have hk2 : (2:ℝ)≤k := by exact_mod_cast hk
      have hCap : (1:ℝ)/(2*(k:ℝ)^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith only [hk2,sq_nonneg ((k:ℝ)-2)])
      have hLeak : (k:ℝ)*β≤1 := H.le.trans hCap
      obtain ⟨hx',hR'⟩ := near_plane_contraction_preserves_basic ed x S k P hK hx hp
        (fun e => (hr e).1) hLeak
      have hS' := hS
      obtain ⟨j,hj⟩ := hS'
      have hSmall : Fintype.card X < m := by
        rw [← hm]
        exact Fintype.card_subtype_lt (not_not.mpr hj)
      have hRank (e : X) : 2≤(ed' e).card ∧ (ed' e).card≤n :=
        ⟨hR' e,(contractPlaneEdge_card_le ed S e.val).trans (hr e.val).2⟩
      obtain ⟨p,hLaw,hMarg⟩ := ih (Fintype.card X) hSmall (Option V) X rfl ed' x'
        (hSmall.le.trans (hm ▸ hN)) hRank hx' (fun e => hp e.val)
      have hline (e : E) (heS : e∈S) : (k:ℝ)*β≤edgeMass ed x e := by
        let es (j : ↥S) := ed j.val
        let xs (j : ↥S) := x j.val
        have HS : (∑ j : ↥S,xs j)=∑ j∈S,x j :=
          (Finset.sum_subtype S (fun _ => Iff.rfl) x).symm
        have HR : 0≤rankFactor k-∑ j,xs j := by rwa [HS]
        have HB : rankFactor k-∑ j,xs j≤31*(k:ℝ)^3*samplingEps n := by rwa [HS]
        have H' := actual_plane_leak_below_each_line es xs k n
          (plane_finset_restricted_feasible ed x S hx.1) P hK hkN HR HB ⟨e,heS⟩
        rw [HS] at H'
        exact H'.le
      exact one_near_plane_contraction_restoration ed x S k he hS hx.1 P hK hline p hLaw hMarg
    · have hGap := no_eligible_plane_gives_reduced_gap ed x n hn hr
        (positive_basic_no_parallel ed x hx hp) hx.1 H
      exact solve V E ed x hN hr hx hp hGap

#print axioms exact_basic_sampling_from_reduced_gap
end
end FKS
