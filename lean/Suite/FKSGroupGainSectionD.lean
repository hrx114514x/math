import Suite.FKSGroupGainLocalDeficit
import Suite.FKSGroupGainLocalOmissionExpected
import Suite.FKSGroupGainAbsorb

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gainExpectedLowPair_rescale (ed : E→Finset V) (H : Finset E) (h : E→ℝ)
    (p : Finset E→ℝ) (σ τ : ℝ) :
    gainExpectedLowPair ed h H (σ*τ) p=gainExpectedLowPair ed h H τ p/σ := by
  unfold gainExpectedLowPair
  have Hscale (s t : Finset E) : gainLowPair ed h H (σ*τ) s t=(1/σ)*gainLowPair ed h H τ s t := by
    unfold gainLowPair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [div_mul_eq_div_div,div_eq_mul_inv _ σ,one_div,mul_comm,mul_div_assoc]
  change gainPairAverage p (fun s t => gainLowPair ed h H (σ*τ) s t)=_
  simp_rw [Hscale]
  rw [gainPairAverage_scale]
  ring

/-- Exact gain subsection (D), under the original finite unit law,
residual clique gap and one/two-high-label insertion hypotheses.
The exceptional loss and both low-interference orientations are
included with the manuscript constants. -/
theorem gain_section_D_unit
    (ed : E→Finset V) (H : Finset E) (y h : E→ℝ) (p : Finset E→ℝ)
    (c ω σ τ ρ : ℝ) (bad : Finset (Finset E))
    (hc : 0<c) (hω0 : 0≤ω) (hω : ω≤c/2)
    (hσ : 0<σ) (hσsmall : 7*σ<1) (hτ : 0<τ)
    (hp : Law ed p) (hy : ∀ e∈H,0≤y e) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) (hHigh : ∀ f∈H,τ≤h f)
    (hTarget : ∀ e∈H,marginal p e≤(1+ω/((ed e).card:ℝ)^3)*y e)
    (hNear : ∀ s,0<p s→s∉bad→ GainLocalInsertBound ed h H s (σ*τ))
    (hGap : gainResidualCliqueGap ed H y c) (hBad : (∑ s∈bad,p s)≤ρ) :
    let M := gainExpectedNonIsolatedLinks ed H p
    let A := gainExpectedLowPair ed h H τ p
    let B₀ := gainOmitted H (gainDeclaredPartners ed h H (σ*τ) bad) p
    let G := gainHighMoment ed H (marginal p)
    let D' := gainClipD ed H (marginal p) (fun e => min (y e) (marginal p e))
    B₀≤M+2*A/σ+2*(Fintype.card E:ℝ)*ρ ∧
      G≤(1+2/c)*B₀ ∧ D'≤ω*(2*G+M) := by
  classical
  let δ := σ*τ
  have hδ : 0<δ := mul_pos hσ hτ
  have hHigh' (e : E) (he : e∈H) : δ+6*δ<h e := by
    have H := mul_lt_mul_of_pos_right hσsmall hτ
    change 7*σ*τ<1*τ at H
    have He := hHigh e he
    dsimp only [δ]
    nlinarith only [H,He]
  have HB := gain_B0_bound_actual_local ed H h p δ δ ρ bad hne hh hp hδ le_rfl hHigh' hNear hBad
  have HG := gain_G_le_actual_omitted_local ed H y h p c ω δ δ bad hc hω0 hω hp hy hh hne
    hHigh' hTarget hNear hGap
  have HD := gain_clip_D_bound_actual ed H p y ω hω0 hp.1 hp.2.1 hy
    (fun e _ => (hne e).card_pos) hTarget
  refine ⟨?_,HG,HD⟩
  change gainOmitted H (gainDeclaredPartners ed h H δ bad) p≤_
  change _≤_+2*gainExpectedLowPair ed h H (σ*τ) p+_ at HB
  rw [gainExpectedLowPair_rescale ed H h p σ τ] at HB
  convert HB using 1 <;> ring

#print axioms gain_section_D_unit
end
end FKS
