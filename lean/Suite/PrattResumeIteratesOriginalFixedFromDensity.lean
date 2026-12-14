import Suite.PrattResumeIteratesOriginalSimultaneousProduct
import Suite.PrattResumeIteratesSeedDensityToProbability

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

theorem pratt_iterates_near_one_actual_seed_from_density
    (primeOnly : Bool) (ε η a b : ℝ)
    (e1 : ε≤1) (η0 : 0<η) (η1 : η<1/6)
    (a0 : 0<a) (a1 : a<1) (b1 : 1<b)
    (hBV : PrattIteratesDyadicBV)
    (hDensity : PrattIteratesCappedDyadDensity η (1-ε/2) 2 (fun z=>a<z ∧ z<b)) :
    ∃ U : Set ℝ, IsOpen U ∧ (1:ℝ)∈U ∧
      Tendsto (fun M : ℕ=>((prattFixedTimeStripeErrors primeOnly M ε U).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  refine ⟨Set.Ioo a b,isOpen_Ioo,⟨a1,b1⟩,?_⟩
  exact pratt_iterates_seed_from_capped_dyad_density primeOnly η (1-ε/2) 2 a η0 η1
    (by linarith) (by norm_num) a0 (fun z=>a<z ∧ z<b) (fun _ x=>x.1) hBV hDensity

/-- Joint exact real-cutoff divisibility and uniform product
assertions from the literal BV input and source's near-one
preceding-depth stripe density. No additional density hypothesis. -/
theorem pratt_iterates_fixed_time_and_product_from_original_density
    (primeOnly : Bool) (ε η a b : ℝ)
    (e0 : 0<ε) (e1 : ε≤1) (η0 : 0<η) (η1 : η<1/6)
    (a0 : 0<a) (a1 : a<1) (b1 : 1<b)
    (hBV : PrattIteratesDyadicBV)
    (hDensity : PrattIteratesCappedDyadDensity η (1-ε/2) 2 (fun z=>a<z ∧ z<b)) :
    (Tendsto (fun x : ℝ=>((prattAmbientFixedErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0)) ∧
    (Tendsto (fun x : ℝ=>((prattOriginalPhiProductErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0)) := by
  have hNear:=pratt_iterates_near_one_actual_seed_from_density primeOnly ε η a b
    e1 η0 η1 a0 a1 b1 hBV hDensity
  exact ⟨pratt_iterates_original_fixed_time_prefix_typical primeOnly ε e0 e1 hNear,
    pratt_iterates_original_phi_product_uniform primeOnly ε e0 e1 hNear⟩

#print axioms pratt_iterates_near_one_actual_seed_from_density
#print axioms pratt_iterates_fixed_time_and_product_from_original_density
end
end Pratt
