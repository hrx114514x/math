import Suite.PPTV15RationalRescaleGrid
import Suite.PPTV15ChainNormalize

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Extend a discrete family built at rational t to every sufficiently
small real τ, maintaining rational factors and the exact fifth-power
trace/pair exponents (fixed factor 32 in the total trace only). -/
theorem rational_chain_fifth_power_reset
    (X : ℚ→Matrix (A×B) (A×B) ℂ) (a : A→ℂ) (P : I→Matrix A A ℂ) (Q : I→Matrix B B ℂ)
    (m L : ℕ) (δ C H : ℝ) (hδ : 0<δ) (hC : 0≤C) (hH : 0≤H)
    (hX : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤δ →
      RationalPPTChain m A B (X t) ∧
      LeanSuite.GlueV10.form (bobMarginal (X t)) a a=1 ∧ (X t).trace.re≤C/(t:ℝ)^5 ∧
      ∀ i,(((P i ⊗ₖ Q i)*X t).trace).re≤H*(t:ℝ)^(5*L)) :
    ∃ ε : ℝ, 0<ε ∧ ∃ Z : ℝ→Matrix (A×B) (A×B) ℂ, ∀ t : ℝ, 0<t → t≤ε →
      RationalPPTChain m A B (Z t) ∧
      LeanSuite.GlueV10.form (bobMarginal (Z t)) a a=1 ∧ (Z t).trace.re≤(32*C)/t ∧
      ∀ i,(((P i ⊗ₖ Q i)*Z t).trace).re≤H*t^L := by
  classical
  obtain ⟨d,hd,hdδ⟩ := exists_rat_btwn hδ
  let ε : ℝ := (d:ℝ)^5
  have D0 : 0<(d:ℝ) := hd
  let s (t : ℝ) : ℚ := if ht : 0<t ∧ t≤ε then
    Classical.choose (rational_grid_fifth_power d D0 t ht.1 ht.2) else 0
  refine ⟨ε,by positivity,fun t => X (s t),fun t ht hte => ?_⟩
  have hh : 0<(s t:ℝ) ∧ (s t:ℝ)≤(d:ℝ) ∧ (s t:ℝ)^5≤t ∧ t≤32*(s t:ℝ)^5 := by
    unfold s
    rw [dif_pos ⟨ht,hte⟩]
    exact Classical.choose_spec (rational_grid_fifth_power d D0 t ht hte)
  obtain ⟨p,z,tr,pair⟩ := hX (s t) hh.1 (hh.2.1.trans hdδ.le)
  refine ⟨p,z,tr.trans ?_,fun i => (pair i).trans ?_⟩
  · apply (div_le_div_iff₀ (pow_pos hh.1 5) ht).mpr
    nlinarith [mul_le_mul_of_nonneg_left hh.2.2.2 hC]
  · rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hh.1.le _) hh.2.2.1 _) hH

#print axioms rational_chain_fifth_power_reset
end
end LeanSuite.PPTSlot
