import Suite.PrattResumeLabelPrimeCardLower
import Suite.PrattResumeLabelRenewalMass
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_labels_prime_count_real_lower (H : PrattLabelsExternalH) :
    ∀ᶠ u : ℝ in atTop, Real.exp u/(6*u)≤((prattLabelExpPrimeCut u).card:ℝ) := by
  have hE : Tendsto (fun u:ℝ=>Real.exp u/2) atTop atTop := by
    simpa only [div_eq_mul_inv] using Real.tendsto_exp_atTop.atTop_mul_const (by norm_num : (0:ℝ)<2⁻¹)
  have hNat := (tendsto_nat_floor_atTop (α:=ℝ)).comp hE
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hNat
  filter_upwards [hNat.eventually (pratt_labels_prime_window_lower H),
    hL.eventually (eventually_ge_atTop (1:ℝ)),hE.eventually (eventually_ge_atTop (3:ℝ)),
    eventually_ge_atTop (1:ℝ)] with u hP hL hE hu
  let x := Real.exp u
  let X := ⌊x/2⌋₊
  let U := Real.log (X:ℝ)
  change 3≤x/2 at hE
  change 1≤U at hL
  have hx : 0<x := Real.exp_pos _
  have hX₀ : 0<(X:ℝ) := by
    unfold X
    exact_mod_cast (show 1≤⌊x/2⌋₊ from Nat.le_floor (by norm_num; linarith))
  have hXup : (X:ℝ)≤x/2 := Nat.floor_le (by positivity)
  have hXlo : x/3≤(X:ℝ) := by
    have hh := Nat.lt_floor_add_one (x/2)
    change x/2<(X:ℝ)+1 at hh
    linarith
  have hV : U≤u := by
    change Real.log (X:ℝ)≤u
    rw [←Real.log_exp u]
    exact Real.log_le_log hX₀ (by linarith)
  have hSub : ((Finset.Icc (X+1) (2*X)).filter Nat.Prime)⊆prattLabelExpPrimeCut u := by
    intro p hp
    obtain ⟨hp,hPP⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp₀,hpU⟩:=Finset.mem_Icc.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
      Nat.le_floor ((Nat.cast_le.mpr hpU).trans (by push_cast; linarith))⟩,hPP⟩
  change (X:ℝ)/(2*U)≤_ at hP
  refine le_trans ?_ (hP.trans (Nat.cast_le.mpr (Finset.card_le_card hSub)))
  calc
    _ = (x/3)/(2*u) := by change x/(6*u)=_; ring
    _ ≤ (X:ℝ)/(2*u) := div_le_div_of_nonneg_right hXlo (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left hX₀.le (by linarith) (by linarith)

#print axioms pratt_labels_prime_count_real_lower
end
end Pratt
