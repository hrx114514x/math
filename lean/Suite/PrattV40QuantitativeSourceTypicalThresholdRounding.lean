import Suite.PrattV40QuantitativeSourceRealToNatCutoff
import Suite.PrattV40QuantitativeLogStarGainSubpower
import Suite.PrattResumeHeightSourceRounding

namespace QuantitativePratt
open Classical Filter
noncomputable section

theorem source_typical_floor_thresholds (A c₃ γ : ℝ) (hA : 1≤A) (hc : 0<c₃) (hγ : 0<γ) :
    ∀ᶠ T : ℝ in atTop,
      let N := ⌊T⌋₊
      let R := Real.log T
      let G := Real.exp (γ*(sourceLogStar T:ℝ))
      let Y := Pratt.prattSourceCutoff A T
      let Y' := Pratt.prattSourceCutoff (4*A) N
      let H := Nat.ceil ((4*A+1)*(N:ℝ)*Real.log N/(c₃*Real.exp (γ*(sourceLogStar N:ℝ))))
      let J := Pratt.prattSourceDepth A T
      4≤N ∧ Y≤Y' ∧
        ((Nat.log 2 N+H+J+2:ℕ):ℝ) ≤
          ((4*A+1)*Real.exp γ/c₃+A+5)*T*R/G := by
  have hG := source_logstar_gain_subpower γ 2 hγ (by norm_num)
  filter_upwards [hG,eventually_ge_atTop (8:ℝ)] with T hG hT
  intro N R G Y Y' H J
  have hT4 : 4≤T := by linarith
  have hT0 : 0<T := by linarith
  obtain ⟨hNT,hNT',hNR,hNR'⟩:=source_floor_scale_bounds T hT4
  have hN4 : 4≤N := by exact_mod_cast (show (4:ℝ)≤N by linarith)
  have hGpos : 0<G := Real.exp_pos _
  have hRpos : 0<R := Real.log_pos (by linarith)
  have hGsmall : G≤R := by simpa [R,G] using hG
  have hTR : T≤T*R/G := (le_div_iff₀ hGpos).mpr (mul_le_mul_of_nonneg_left hGsmall hT0.le)
  have hTN : 1≤T*R/G := by linarith
  have hRN : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hY : Y≤Y' := by
    unfold Y Y' Pratt.prattSourceCutoff
    apply Nat.ceil_mono
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul hNT hNR (by positivity : 0≤R/2) (by positivity : 0≤(N:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left H (show 0≤4*A by linarith)]
  have hG' := source_logstar_floor_gain T γ (by linarith) hγ.le
  let GN := Real.exp (γ*(sourceLogStar (N:ℕ):ℝ))
  have hGN0 : 0<GN := Real.exp_pos _
  have hGinv : 1/GN≤Real.exp γ/G := by
    have H : G*Real.exp (-γ)≤GN := by
      rw [mul_comm]
      exact hG'
    have H₁ := one_div_le_one_div_of_le (show 0<G*Real.exp (-γ) by positivity) H
    refine H₁.trans_eq ?_
    rw [Real.exp_neg]
    field_simp <;> ring
  have hNatLog : (Nat.log 2 N:ℝ)≤T := by
    have H : Nat.log 2 N≤N := (Nat.lt_two_pow_self).le.trans (Nat.pow_log_le_self 2 (by omega))
    exact (Nat.cast_le.mpr H).trans hNT'
  have hH : (H:ℝ)≤(4*A+1)*Real.exp γ/c₃*(T*R/G)+1 := by
    have hC : 0≤(4*A+1)*(N:ℝ)*Real.log N/c₃ := by positivity
    have HA := (Nat.ceil_lt_add_one (show 0≤(4*A+1)*(N:ℝ)*Real.log N/(c₃*GN) by positivity)).le
    have HB : (N:ℝ)*Real.log N≤T*R := mul_le_mul hNT' hNR' hRN (by positivity)
    have HC : (4*A+1)*(N:ℝ)*Real.log N/(c₃*GN)≤(4*A+1)*Real.exp γ/c₃*(T*R/G) := by
      calc
        _ = ((4*A+1)/c₃*((N:ℝ)*Real.log N))*(1/GN) := by ring
        _ ≤ ((4*A+1)/c₃*(T*R))*(Real.exp γ/G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left HB (by positivity)) hGinv (by positivity) (by positivity)
        _ = _ := by ring
    exact HA.trans (add_le_add_right HC 1)
  have hJ : (J:ℝ)≤A*T+1 := (Pratt.pratt_source_depth_bounds A T (by positivity)).2
  refine ⟨hN4,hY,?_⟩
  push_cast
  let S := T*R/G
  change (Nat.log 2 N:ℝ)+(H:ℝ)+(J:ℝ)+2≤((4*A+1)*Real.exp γ/c₃+A+5)*T*R/G
  have HT : (A+1)*T≤(A+1)*S := mul_le_mul_of_nonneg_left hTR (by linarith)
  have HS : 1≤S := hTN
  have Hnew : (Nat.log 2 N:ℝ)+(H:ℝ)+(J:ℝ)+2 ≤ ((4*A+1)*Real.exp γ/c₃+A+5)*S := by
    change (H:ℝ)≤(4*A+1)*Real.exp γ/c₃*S+1 at hH
    linarith
  exact Hnew.trans_eq (by dsimp [S]; ring)

#print axioms source_typical_floor_thresholds
end
end QuantitativePratt
