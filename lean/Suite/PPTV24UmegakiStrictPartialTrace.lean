import Suite.PPTV24PetzModularDPI
import Suite.PPTV24RelativeModularActualQuadratic

namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder
open LeanSuite.GlueV10 (marginalL)
noncomputable section
set_option maxHeartbeats 1000000
variable {R A : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A] [Nonempty A]

theorem spectral_UMegaki_strict_partial_trace (ρ σ : Matrix (R×A) (R×A) ℂ)
    (r : ρ.PosDef) (s : σ.PosDef) :
    spectralUmegakiFinite (marginalL ρ) (marginalL σ) (petz_marginal_strict ρ r).1 (petz_marginal_strict σ s).1≤
      spectralUmegakiFinite ρ σ r.1 s.1 := by
  have H := partial_trace_modularLogQuadratic_data_processing ρ σ r s
  have e : modularLogQuadratic ρ σ r s=spectralUmegakiFinite ρ σ r.1 s.1 :=
    relative_modular_exact_Umegaki_quadratic ρ σ r s
  have e' : modularLogQuadratic (marginalL ρ) (marginalL σ) (petz_marginal_strict ρ r) (petz_marginal_strict σ s)=
      spectralUmegakiFinite (marginalL ρ) (marginalL σ) (petz_marginal_strict ρ r).1 (petz_marginal_strict σ s).1 :=
    relative_modular_exact_Umegaki_quadratic (marginalL ρ) (marginalL σ)
      (petz_marginal_strict ρ r) (petz_marginal_strict σ s)
  simpa only [e,e'] using H

#print axioms spectral_UMegaki_strict_partial_trace
end
end LeanSuite.PPTSlot
