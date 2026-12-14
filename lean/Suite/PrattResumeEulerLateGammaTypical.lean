import Suite.PrattResumeMertensExpGamma
import Suite.PrattResumeEulerLateTripleTypical

namespace Pratt
open Filter
open scoped Topology Classical
noncomputable section

/-- The original late three-observable convergence in both true
dyads: the Mertens normalization is proved, so only the genuine
simultaneous-prime-seed input remains. -/
theorem pratt_euler_late_triple_typical_from_stripes (primeOnly : Bool)
    (hSeed : ∀ δ : ℝ,0<δ→Tendsto (fun M : ℕ=>
      (((prattLateInputDyad primeOnly M).filter (fun n=>
        ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) δ)).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun M : ℕ=>((prattEulerLateTripleErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) :=
  pratt_euler_late_triple_typical primeOnly pratt_mertens_exp_gamma_uniform_inputs hSeed ε hε

#print axioms pratt_euler_late_triple_typical_from_stripes
end
end Pratt
