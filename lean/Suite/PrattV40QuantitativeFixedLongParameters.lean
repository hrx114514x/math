import Suite.PrattV40QuantitativeLogStarGainSubpower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Classical Filter
noncomputable section

theorem source_fixed_saving_parameters (a c₃ γ : ℝ) (ha : 0<a) (hc : 0<c₃) (hγ : 0<γ) :
    ∀ᶠ T : ℕ in atTop,
      let R := Real.log T
      let e := 4*Real.log R/R
      1≤R ∧ 2/a≤c₃*Real.exp (γ*(sourceLogStar T:ℝ)) ∧
        e≤ a/(176*R^(1/4:ℝ)) := by
  have nCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have rGrow := Real.tendsto_log_atTop.comp nCast
  have hBig := rGrow.eventually (eventually_ge_atTop (max 1 ((2816/a)^2)))
  let j := Nat.ceil ((2/a/c₃)/γ)
  have hStar := nCast.eventually (sourceLogStar_eventually_large j)
  filter_upwards [hBig,hStar] with T hBig hStar
  intro R e
  have hR1 : 1≤R := (le_max_left _ _).trans hBig
  have hR0 : 0<R := by linarith
  refine ⟨hR1,?_,?_⟩
  · have H : (2/a/c₃)/γ≤(sourceLogStar T:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hStar)
    have H := (div_le_iff₀ hγ).mp H
    have H := (div_le_iff₀ hc).mp H
    have Hexp := Real.add_one_le_exp (γ*(sourceLogStar T:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right Hexp hc.le]
  · let V := R^(1/4:ℝ)
    have hV : 0<V := Real.rpow_pos_of_pos hR0 _
    have hV4 : V^4=R := by
      dsimp [V]
      rw [←Real.rpow_natCast,←Real.rpow_mul hR0.le]
      norm_num
    have hVform : V = Real.exp (Real.log R/4) := by
      dsimp [V]
      rw [Real.rpow_def_of_pos hR0]
      congr 1
      ring
    have hLog : Real.log R≤4*V := by
      rw [hVform]
      linarith [Real.add_one_le_exp (Real.log R/4)]
    have hS : (2816/a)^2≤V^4 := by rw [hV4]; exact (le_max_right _ _).trans hBig
    have hV2 : 2816/a≤V^2 := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0<2816/a+V^2 by positivity)]
    apply (le_div_iff₀ (show 0<176*V by positivity)).mpr
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hR0).mpr
    have h1 : 2816≤a*V^2 := (div_le_iff₀ ha).mp hV2 |>.trans_eq (mul_comm _ _)
    have h2 := mul_le_mul_of_nonneg_right hLog (show 0≤4*(176*V) by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0≤V^2 by positivity)
    calc
      _ ≤ 2816*V^2 := by nlinarith [h2]
      _ ≤ a*V^4 := by nlinarith [h3]
      _ = a*R := by rw [hV4]

#print axioms source_fixed_saving_parameters
end
end QuantitativePratt
