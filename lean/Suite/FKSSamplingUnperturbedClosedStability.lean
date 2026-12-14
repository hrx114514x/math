import Suite.FKSSamplingVerifiedStabilityAssembly
import Suite.FKSGroupGainFullSharedComparison

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The finite price-level stable comparison in the original sampling
manuscript, with no assumed margin or coupling: the exact shared
component-charge comparison is instantiated on the scaled live law
with zero clipping. -/
theorem ordinary_sampling_stability_closed (ed : E → Finset V) (h x : E → ℝ)
    (P : Finset E → ℝ) (n : ℕ) (v₀ : V)
    (hP : Law ed P) (hn : 1 ≤ n) (hnE : Fintype.card E ≤ n)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (hRanks : ∀ e,2 ≤ (ed e).card)
    (hFeas : Feasible ed x) (hMarg : ∀ j,marginal P j ≤ edgeMass ed x j)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty) :
    ActualSamplingStableComparison ed h P n := by
  classical
  have hR (e : E) : 1 ≤ (ed e).card := (by decide : 1 ≤ 2).trans (hRanks e)
  have hLin : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e) :=
    feasible_all_columns_independent ed x hx hxp
  have hMarg₁ (e : E) : rankFactor (ed e).card*marginal P e ≤ x e := by
    have H := mul_le_mul_of_nonneg_left (hMarg e) (rankFactor_pos (hR e)).le
    unfold edgeMass discount at H
    have H' : rankFactor (ed e).card*(1/rankFactor (ed e).card*x e)=x e := by
      field_simp [(rankFactor_pos (hR e)).ne']
    rwa [H'] at H
  apply actual_sampling_stability_from_shared_charge_estimates ed h x P n hP hn
    (fun m _=>(Finset.card_le_univ m).trans hnE)
    hx hxp hInj hRanks hFeas hMarg₁ hh hne
  intro Bad ρ τ hτ hBad hTest ℓ hℓ
  let bad := (Finset.univ : Finset (Finset E)).filter Bad
  let d := actualSamplingDemand ed P
  let y := marginal P
  have hPred : (fun m=>m∈bad)=Bad := by
    funext m
    exact propext (by simp [bad])
  have hBadCard : (∑ s∈bad,P s) ≤ ρ := by
    simpa only [bad,Finset.sum_filter,sampleBadMass] using hBad
  have hTest' : SamplingTests ed h P (fun m=>m∈bad) τ (samplingSigma*τ) := hPred.symm ▸ hTest
  have hd : Feasible ed d := sampling_demand_feasible ed P x hFeas hP.1 hR hMarg
  have heq : edgeMass ed d=y := sampling_demand_exact ed P hR
  have hX (e : E) (_ : e∈priceHigh h τ Finset.univ) :
      0 ≤ y e ∧ marginal P e ≤ (1+(0:ℝ))*y e ∧ edgeMass ed d e=min (y e) (marginal P e) := by
    have HY : 0 ≤ y e := by unfold y marginal; exact Finset.sum_nonneg (fun m _=>by split <;> simp [hP.1])
    exact ⟨HY,by simp [y],by simp [heq,y]⟩
  obtain ⟨cost,hLo,hUp⟩ := gain_full_shared_comparison ed h d y P bad τ samplingSigma ℓ 0 ρ n v₀
    hn hnE hP hd hRanks hInj hLin le_rfl (by norm_num) hX hτ samplingSigma_bounds.1
    samplingSigma_bounds.2 hh hne hTest' hℓ hBadCard
  let E₀ := gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal P)
  let A := highLowLoss ed h τ P
  let fee := 2*(26+2/3)*A/samplingSigma
  have hLo' : 2*E₀ ≤ cost := by
    simpa only [E₀,y,min_self,gainClipD,sub_self,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero] using hLo
  let off := samplingActualPairOffset ed h τ samplingSigma P Bad hτ
    samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne hTest
  let Z := samplingActualMeanMarkStats ed h τ samplingSigma ℓ P Bad off
  have hUp' : (Z.regular+Z.dirtyLarge)/20000+Z.single/16-2*Z.dirty-2*Z.boundary-
      100*(n:ℝ)^2*ρ-fee ≤ 2*E₀-cost := by
    have HF : (2*(26+2/3)/samplingSigma)*highLowLoss ed h τ P=fee := by unfold fee A; ring
    rw [HF] at hUp
    have hext (B₁ B₂ : Finset E → Prop)
        (ht₁ : SamplingTests ed h P B₁ τ (samplingSigma*τ))
        (ht₂ : SamplingTests ed h P B₂ τ (samplingSigma*τ)) (he : B₁=B₂) :
        samplingActualMeanMarkStats ed h τ samplingSigma ℓ P B₁
          (samplingActualPairOffset ed h τ samplingSigma P B₁ hτ
            samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne ht₁) =
        samplingActualMeanMarkStats ed h τ samplingSigma ℓ P B₂
          (samplingActualPairOffset ed h τ samplingSigma P B₂ hτ
            samplingSigma_bounds.1 samplingSigma_bounds.2 hh hne ht₂) := by
      subst B₂
      rfl
    have hZ := hext (fun m=>m∈bad) Bad hTest' hTest hPred
    change _ = Z at hZ
    rw [hZ] at hUp
    exact hUp
  refine ⟨cost-fee,100*(n:ℝ)^2*ρ,le_rfl,?_,?_⟩
  · linarith only [hUp']
  · change 2*E₀ ≤ cost-fee+fee
    linarith only [hLo']

#print axioms ordinary_sampling_stability_closed
end
end FKS
