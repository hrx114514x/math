import Suite.FKSSamplingActualLower
import Suite.FKSSamplingActualTolerance

namespace FKS
open Set
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingActualSideOffset (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ ≤ 1/1000)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (s : Finset E) (e : E) : ℝ :=
  if H : 0<P s ∧ ¬Bad s then
    (samplingTolerantDrawFromTests ed h τ σ (1/100) P Bad hτ hσ hσ'
      (by norm_num) (by norm_num) hne hh hTest s H.1 H.2).offset e
  else 0

theorem sampling_actual_side_offset_live (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ ≤ 1/1000)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (s : Finset E) (hs : 0<P s) (hBad : ¬Bad s) (e : E)
    (ℓ : ℝ) (hℓ : ℓ∈samplingToleranceInterval) :
    samplingActualSideOffset ed h τ σ P Bad hτ hσ hσ' hh hne hTest s e=
      (samplingTolerantDrawFromTests ed h τ σ ℓ P Bad hτ hσ hσ'
        ((by norm_num : (0:ℝ) ≤ 1/100).trans hℓ.1) hℓ.2 hne hh hTest s hs hBad).offset e := by
  unfold samplingActualSideOffset
  rw [dif_pos ⟨hs,hBad⟩]
  exact tolerant_offsets_dont_depend_on_tolerance ed h s τ σ _ _ _ _ rfl e

def samplingActualPairOffset (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ ≤ 1/1000)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (s t : Finset E) (u : highComponentVertex h τ s t) : ℝ :=
  u.elim
    (fun e=>samplingActualSideOffset ed h τ σ P Bad hτ hσ hσ' hh hne hTest t e.val)
    (fun e=>samplingActualSideOffset ed h τ σ P Bad hτ hσ hσ' hh hne hTest s e.val)

theorem sampling_actual_pair_offset_live (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ ≤ 1/1000)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) (hℓ : ℓ∈samplingToleranceInterval)
    (s t : Finset E) (hs : 0<P s) (ht : 0<P t) (hBs : ¬Bad s) (hBt : ¬Bad t) :
    let U := samplingTolerantDrawFromTests ed h τ σ ℓ P Bad hτ hσ hσ'
      ((by norm_num : (0:ℝ) ≤ 1/100).trans hℓ.1) hℓ.2 hne hh hTest s hs hBs
    let W := samplingTolerantDrawFromTests ed h τ σ ℓ P Bad hτ hσ hσ'
      ((by norm_num : (0:ℝ) ≤ 1/100).trans hℓ.1) hℓ.2 hne hh hTest t ht hBt
    ∀ u : highComponentVertex h τ s t,
      samplingActualPairOffset ed h τ σ P Bad hτ hσ hσ' hh hne hTest s t u=
        u.elim (fun e=>W.offset e.val) (fun e=>U.offset e.val) := by
  intro U W u
  cases u with
  | inl e => exact sampling_actual_side_offset_live ed h τ σ P Bad hτ hσ hσ' hh hne hTest t ht hBt e.val ℓ hℓ
  | inr e => exact sampling_actual_side_offset_live ed h τ σ P Bad hτ hσ hσ' hh hne hTest s hs hBs e.val ℓ hℓ

#print axioms sampling_actual_pair_offset_live
end
end FKS
