import Suite.PrattV14AmplificationUnion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open scoped Topology
open Filter
noncomputable section
set_option maxHeartbeats 5000000

/-- Source ℓ=floor(αT) factorial amplification beats every fixed
power of L=e^T, including the extra log x prime denominator. -/
theorem pratt_seed_factorial_log_power_decay (α C B : ℝ) (hα : 0<α) (hC : 0≤C) (hB : 0≤B) :
    Tendsto (fun T : ℝ=>Real.exp (B*T)*C^⌊α*T⌋₊/(⌊α*T⌋₊.factorial:ℝ))
      atTop (𝓝 0) := by
  let k (T : ℝ) := ⌊α*T⌋₊
  let R := Real.exp (B/α)
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    refine ⟨(n:ℝ)/α,fun T hT=>?_⟩
    change n≤⌊α*T⌋₊
    have HH := (div_le_iff₀ hα).mp hT
    have Hα : (n:ℝ)≤α*T := by linarith only [HH]
    exact (Nat.le_floor_iff ((Nat.cast_nonneg _).trans Hα)).mpr Hα
  have HR := ((factorial_amplification_beats_geometric C R).comp hk).const_mul R
  rw [mul_zero] at HR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HR
    (Eventually.of_forall (fun T=>by positivity))
  apply Eventually.of_forall
  intro T
  have hFloor := Nat.lt_floor_add_one (α*T)
  have H₁ : B*T≤(B/α)*((k T:ℝ)+1) := by
    have hh : T≤((k T:ℝ)+1)/α := (le_div_iff₀ hα).mpr (by
      change α*T<(k T:ℝ)+1 at hFloor
      linarith only [hFloor])
    have H := mul_le_mul_of_nonneg_left hh hB
    exact H.trans_eq (by ring)
  have H₂ : Real.exp (B*T)≤R*R^(k T) := by
    refine (Real.exp_le_exp.mpr H₁).trans_eq ?_
    unfold R
    rw [mul_add,Real.exp_add,mul_one,mul_comm (B/α) (k T:ℝ),Real.exp_nat_mul,mul_comm]
  change Real.exp (B*T)*C^(k T)/((k T).factorial:ℝ) ≤
    R*((R*C)^(k T)/((k T).factorial:ℝ))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H₂ (by positivity)) (by positivity)).trans_eq
  rw [mul_pow]
  ring

#print axioms pratt_seed_factorial_log_power_decay
end
end Pratt
