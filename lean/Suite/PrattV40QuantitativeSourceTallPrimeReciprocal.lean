import Suite.PrattV40QuantitativeSourcePowerCarmichaelAssembly
import Suite.PrattV40QuantitativeFixedLongPowerPrimeHeight
import Suite.PrattV40QuantitativeSourceLongPrimeReciprocalDyad
import Suite.PrattV40QuantitativeSourcePowerThresholdRounding

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

theorem source_tall_prime_reciprocal_power (b : ℝ) (hb : 0<b) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ p∈sourceTallPrimeSet X ⌊b*Real.log (X:ℝ)⌋₊,1/(p:ℝ))≤C*(X:ℝ)^(-ε) := by
  obtain ⟨δ,C,hδ,hC,H⟩:=source_prime_height_power_saving b hb
  obtain ⟨U₀,hU₀⟩:=eventually_atTop.mp H
  let κ := b*Real.log 2
  let ε := κ*δ
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hε : 0<ε := by dsimp [ε]; positivity
  let D := C*(2:ℝ)^(1-δ)*(2:ℝ)^δ/(1-Real.exp (-δ*Real.log 2))
  have hDen : 0<1-Real.exp (-δ*Real.log 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hδ hlog]))
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨ε,D,hε,hD,?_⟩
  filter_upwards [source_floor_power_eventual κ hκ (max U₀ 1),eventually_ge_atTop (1:ℕ)] with X hX hX1
  let U := ⌊(X:ℝ)^κ⌋₊
  let J := ⌊b*Real.log (X:ℝ)⌋₊
  let Q := sourceTallPrimeSet X J
  obtain ⟨hU,hYU,hY⟩ := hX
  have hU1 : 0<U := (le_max_right _ _).trans hU
  have hXR : (0:ℝ)<X := by exact_mod_cast hX1
  have hXL : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hTall (p : ℕ) (hp : p∈Q) : p.Prime ∧ b*Real.log X<(Pratt.height p:ℝ) ∧ p≤X := by
    obtain ⟨hI,hP,hJ⟩:=Finset.mem_filter.mp hp
    have hs : ((J+1:ℕ):ℝ)≤Pratt.height p := by exact_mod_cast Nat.succ_le_of_lt hJ
    exact ⟨hP,(Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hs),(Finset.mem_Icc.mp hI).2⟩
  have hQr (p : ℕ) (hp : p∈Q) : U<p := by
    obtain ⟨hP,hH,hPX⟩:=hTall p hp
    have hLog := Pratt.height_le_log p hP
    have hpLog : (Pratt.height p:ℝ)*Real.log 2≤Real.log (p:ℝ) := by
      have H₁ := (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hLog).trans
        (Nat.pow_log_le_self 2 hP.ne_zero)
      have hr : (2:ℝ)^Pratt.height p≤p := by exact_mod_cast H₁
      have H₂ := Real.log_le_log (by positivity : 0<(2:ℝ)^Pratt.height p) hr
      simpa only [Real.log_pow] using H₂
    have hE : (X:ℝ)^κ<(p:ℝ) := by
      rw [Real.rpow_def_of_pos hXR]
      have H := mul_lt_mul_of_pos_right hH hlog
      have H' : Real.log (X:ℝ)*κ<Real.log (p:ℝ) := by dsimp [κ]; nlinarith
      exact (Real.lt_log_iff_exp_lt (show (0:ℝ)<p by exact_mod_cast hP.pos)).mp H'
    exact_mod_cast hY.trans_lt hE
  have hCount (N : ℕ) (hN : U≤N) :
      ((Q.filter (fun p=>p≤N)).card:ℝ)≤C*(N:ℝ)^(1-δ) := by
    have hLe : Q.filter (fun p=>p≤N) ⊆ sourcePrimeHeightExceptional N b := by
      intro p hp
      obtain ⟨hP,hPN⟩:=Finset.mem_filter.mp hp
      obtain ⟨hP,hL,hPX⟩:=hTall p hP
      have hlogp := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hP.pos)
        (show (p:ℝ)≤X by exact_mod_cast hPX)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP,
        (mul_le_mul_of_nonneg_left hlogp hb.le).trans hL.le⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hLe)).trans
      (hU₀ N ((le_max_left _ _).trans (hU.trans hN)))
  have H := source_dyadic_count_to_reciprocal Q U hU1 δ C hδ hC.le hQr hCount
  have hPow : (U:ℝ)^(-δ)≤(2:ℝ)^δ*(X:ℝ)^(-ε) := by
    have hYU0 : 0<(X:ℝ)^κ/2 := by positivity
    refine (Real.rpow_le_rpow_of_nonpos hYU0 hYU (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num),←Real.rpow_mul hXR.le,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [show κ * -δ = -ε by dsimp [ε]; ring,div_inv_eq_mul,mul_comm]
  refine H.trans ?_
  dsimp [D]
  have hK : 0≤C*(2:ℝ)^(1-δ) := by positivity
  have hP := mul_le_mul_of_nonneg_left hPow hK
  exact (div_le_div_of_nonneg_right hP hDen.le).trans_eq (by ring)

#print axioms source_tall_prime_reciprocal_power
end
end QuantitativePratt
