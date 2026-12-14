import Suite.PrattResumeLabelPatternBound

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelLegalLimit (C θ κ U : ℝ) : ℝ :=
  ((θ-κ)*Real.log U-Real.log C)/Real.log (8*C)

def prattLabelAllBands (C θ κ U : ℝ) : Finset ℕ :=
  Finset.range (⌊prattLabelLegalLimit C θ κ U⌋₊+1)

theorem pratt_label_legal_limit (C θ κ U : ℝ) (i : ℕ)
    (hC : 2≤C) (hU : 0<U) :
    C*prattLabelBandStart C κ U i≤U^θ ↔ (i:ℝ)≤prattLabelLegalLimit C θ κ U := by
  have hC₀ : 0<C := by linarith
  have hL : 0<Real.log (8*C) := Real.log_pos (by linarith)
  have hp : 0<C*prattLabelBandStart C κ U i := by unfold prattLabelBandStart; positivity
  rw [←Real.log_le_log_iff hp (Real.rpow_pos_of_pos hU θ),
    prattLabelBandStart,Real.log_mul hC₀.ne' (by positivity),
    Real.log_mul (by positivity : ((8*C)^i:ℝ)≠0) (Real.rpow_pos_of_pos hU κ).ne',
    Real.log_pow,Real.log_rpow hU,Real.log_rpow hU,prattLabelLegalLimit,le_div_iff₀ hL]
  constructor <;> intro H <;> nlinarith only [H]

theorem pratt_label_all_bands_exact (C θ κ U : ℝ) (i : ℕ)
    (hC : 2≤C) (hU : 0<U) (hL : 0≤prattLabelLegalLimit C θ κ U) :
    i∈prattLabelAllBands C θ κ U ↔ C*prattLabelBandStart C κ U i≤U^θ := by
  unfold prattLabelAllBands
  rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hL,pratt_label_legal_limit C θ κ U i hC hU]

theorem pratt_label_legal_eventual (C θ κ : ℝ) (hC : 2≤C) (hθκ : κ<θ) :
    ∀ᶠ U : ℝ in atTop, 0≤prattLabelLegalLimit C θ κ U := by
  have hL : 0<Real.log (8*C) := Real.log_pos (by linarith)
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log C/(θ-κ)))] with U hU
  have H := (div_le_iff₀ (sub_pos.mpr hθκ)).mp hU
  exact div_nonneg (by linarith only [H]) hL.le

theorem pratt_label_all_bands_exp_saving (C θ κ U : ℝ) (hC : 2≤C) (hU : 0<U) :
    Real.exp (-((prattLabelAllBands C θ κ U).card:ℝ)*Real.log C)≤
      Real.exp ((Real.log C)^2/Real.log (8*C))*
        U^(-((θ-κ)*Real.log C/Real.log (8*C))) := by
  let L := prattLabelLegalLimit C θ κ U
  let N := prattLabelAllBands C θ κ U
  have hN : L≤(N.card:ℝ) := by
    unfold N prattLabelAllBands
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hlog : 0≤Real.log C := Real.log_nonneg (by linarith)
  calc
    _ ≤ Real.exp (-L*Real.log C) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hN) hlog)
    _ = _ := by
      rw [Real.rpow_def_of_pos hU,←Real.exp_add]
      congr 1
      unfold L prattLabelLegalLimit
      ring

#print axioms pratt_label_all_bands_exact
#print axioms pratt_label_all_bands_exp_saving
end
end Pratt
