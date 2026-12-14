import Suite.PrattResumeIteratesSeedCompanionKernel
import Suite.PrattResumeIteratesSeedSpreadMesh

namespace Pratt
open Set
noncomputable section

theorem pratt_seed_companion_source_G (j : ℕ) (P t θ : ℝ) (hP : 1<P) (ht : 1<t) :
    prattSeedCompanionG j (P^(θ^j)) t = prattSeedSpreadG j θ (Real.log t/Real.log P) := by
  unfold prattSeedCompanionG prattSeedSpreadG
  rw [Real.log_rpow (zero_lt_one.trans hP)]
  rw [show θ^j*Real.log P/Real.log t=θ^j/(Real.log t/Real.log P) by
    field_simp [(Real.log_pos hP).ne',(Real.log_pos ht).ne']]

theorem pratt_seed_companion_source_G_bounds (j : ℕ) (P t b θ : ℝ)
    (hP : 1<P) (hb : 0<b) (hθ : 0<θ) (hL : P^b≤t) (hU : t≤P^(θ^j)) :
    0≤prattSeedCompanionG j (P^(θ^j)) t ∧
        prattSeedCompanionG j (P^(θ^j)) t ≤ prattSeedSpreadG j θ b := by
  have hp0 : 0<P := zero_lt_one.trans hP
  have hPt : 1<P^b := Real.one_lt_rpow hP hb
  have ht := hPt.trans_le hL
  have hT := Real.log_le_log (zero_lt_one.trans hPt) hL
  rw [Real.log_rpow hp0] at hT
  have hT' := Real.log_le_log (zero_lt_one.trans ht) hU
  rw [Real.log_rpow hp0] at hT'
  have hV := Real.log_pos hP
  have hU' : Real.log t / Real.log P∈Icc b (θ^j) :=
    ⟨(le_div_iff₀ hV).mpr hT,(div_le_iff₀ hV).mpr hT'⟩
  rw [pratt_seed_companion_source_G j P t θ hP ht]
  exact ⟨pratt_seed_spread_G_nonnegative hb le_rfl _ hU',
    pratt_seed_spread_G_antitone hθ hb le_rfl
      ⟨le_rfl,hU'.1.trans hU'.2⟩ hU' hU'.1⟩

#print axioms pratt_seed_companion_source_G_bounds
end
end Pratt

