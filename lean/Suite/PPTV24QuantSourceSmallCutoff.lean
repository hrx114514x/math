import Suite.PPTV24QuantSourceActualCost
namespace LeanSuite.PPTSlot
noncomputable section

theorem quant_source_scalar_small_cutoff (a : ℕ) (a1 : 1≤a)
    (H C δ₀ : ℝ) (hH : 0≤H) (hC : 0≤C) (d0 : 0<δ₀) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ,0<t→t≤δ→
      t≤δ₀ ∧ t≤1 ∧ H*t^a≤1 ∧ 3*(H*t^a)^16≤1 ∧ C*t^(6*a)≤1/2 := by
  let K := 6+6*H+2*C
  have Kp : 0<K := by dsimp [K]; linarith
  refine ⟨min δ₀ (1/K),lt_min d0 (by positivity),?_⟩
  intro t t0 tt
  have td : t≤δ₀ := tt.trans (min_le_left _ _)
  have tc : t≤1/K := tt.trans (min_le_right _ _)
  have tmul := (le_div_iff₀ Kp).mp tc
  have ep : 0≤H*t := mul_nonneg hH t0.le
  have ec : 0≤C*t := mul_nonneg hC t0.le
  have t1 : t≤1 := by dsimp [K] at tmul; nlinarith only [tmul,ep,ec]
  have T : t^a≤t := by simpa only [pow_one] using pow_le_pow_of_le_one t0.le t1 a1
  have T' : t^(6*a)≤t := by
    simpa only [pow_one] using pow_le_pow_of_le_one t0.le t1 (show 1≤6*a by omega)
  have Ht : H*t^a≤1/6 :=
    (mul_le_mul_of_nonneg_left T hH).trans (by dsimp [K] at tmul; nlinarith only [tmul,t0,ec])
  have H0 : 0≤H*t^a := mul_nonneg hH (pow_nonneg t0.le _)
  have H1 : H*t^a≤1 := Ht.trans (by norm_num)
  have H16 : (H*t^a)^16≤H*t^a := by
    simpa only [pow_one] using pow_le_pow_of_le_one H0 H1 (by decide : 1≤(16:ℕ))
  have Ct : C*t^(6*a)≤1/2 :=
    (mul_le_mul_of_nonneg_left T' hC).trans (by dsimp [K] at tmul; nlinarith only [tmul,t0,ep])
  refine ⟨td,t1,H1,?_,Ct⟩
  nlinarith only [Ht,H16]

#print axioms quant_source_scalar_small_cutoff
end
end LeanSuite.PPTSlot

