import Suite.FKSGroupGainSectionD
import Suite.FKSGroupGainAbsorb

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Exact comparison reduction for an actual finite matching law.
Only the preceding clipped robust component comparison is assumed;
partner omission and D′ absorption are applied to the actual law. -/
theorem gain_stable_cut_of_clipped_comparison
    (ed : E→Finset V) (H : Finset E) (y h : E→ℝ) (p : Finset E→ℝ)
    (τ ρ : ℝ) (bad : Finset (Finset E))
    (hτ : 0<τ) (hρ : 0≤ρ) (hn : 1≤Fintype.card E)
    (hp : Law ed p) (hy : ∀ e∈H,0≤y e) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) (hHigh : ∀ e∈H,τ≤h e)
    (hEnv : ∀ e∈H,marginal p e≤(1+(1/10^28)/((ed e).card:ℝ)^3)*y e)
    (hNear : ∀ s,0<p s→s∉bad→ GainLocalInsertBound ed h H s ((1/10^18)*τ))
    (hGap : gainResidualCliqueGap ed H y (1/10^6)) (hBad : (∑ s∈bad,p s)≤ρ)
    (hCmp : (1/10^10)*gainExpectedNonIsolatedLinks ed H p≤
      10^20*gainExpectedLowPair ed h H τ p+10^5*(Fintype.card E:ℝ)^2*ρ+
        120*gainClipD ed H (marginal p) (fun e => min (y e) (marginal p e))) :
    gainExpectedNonIsolatedLinks ed H p ≤
      10^32*(gainExpectedLowPair ed h H τ p+(Fintype.card E:ℝ)^2*ρ) := by
  have H := gain_section_D_unit ed H y h p (1/10^6) (1/10^28) (1/10^18) τ ρ bad
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ
    hp hy hh hne hHigh hEnv hNear hGap hBad
  dsimp only at H
  obtain ⟨HB,HG,HD⟩ := H
  let M := gainExpectedNonIsolatedLinks ed H p
  let A := gainExpectedLowPair ed h H τ p
  let G := gainHighMoment ed H (marginal p)
  let D := gainClipD ed H (marginal p) (fun e => min (y e) (marginal p e))
  have HN : 0≤A := by
    unfold A gainExpectedLowPair gainPairAverage
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (hp.1 s)
      (Finset.sum_nonneg (fun t _ => mul_nonneg (hp.1 t)
        (gain_low_pair_nonneg ed h H s t τ hτ hh))))
  have HG' : G≤(1+2*10^6)*(M+2*10^18*A+2*(Fintype.card E:ℝ)*ρ) := by
    apply HG.trans
    norm_num
    have HB' : gainOmitted H (gainDeclaredPartners ed h H ((1/10^18)*τ) bad) p≤
        M+2*10^18*A+2*(Fintype.card E:ℝ)*ρ := by
      convert HB using 1 <;> ring
    nlinarith only [HB']
  exact gain_clipping_absorption_with_exception_size M A (Fintype.card E) ρ G D HN
    (by exact_mod_cast hn) hρ HG' HD hCmp

#print axioms gain_stable_cut_of_clipped_comparison
end
end FKS
