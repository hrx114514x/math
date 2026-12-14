import Suite.PrattResumeLabelDepthMarkedAbelWindow
import Suite.PrattResumeLabelDepthActualRootMarkLaw
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_marked_actual_abel_interval (H : PrattLabelsExternalH) (F : ℕ→ℝ)
    (s t D : ℝ) (hs : 0<s) (hst : s<t) (ht : t≤1) (hD : 0≤D)
    (hF : ∀ᶠ v : ℝ in atTop,
      |(∑ q∈prattLabelExpPrimeCut v,F q)/((prattLabelExpPrimeCut v).card:ℝ)|≤D) :
    ∀ᶠ u : ℝ in atTop,
      let A := (prattLabelExpPrimeCut u).filter (fun q=>s<prattLabelChildMass u q ∧ prattLabelChildMass u q≤t)
      |∑ q∈A,prattLabelMarkedLogWeight q*F q|≤D*((∑ q∈A,prattLabelMarkedLogWeight q)+8) := by
  obtain ⟨v₀,hv₀⟩:=eventually_atTop.mp hF
  let x (u : ℝ) := ⌊Real.exp (s*u)⌋₊
  let m (u : ℝ) := x u+1
  let n (u : ℝ) := ⌊Real.exp (t*u)⌋₊+1
  have hX : Tendsto x atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs))
  have hM : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr (fun r=>?_ )
    filter_upwards [hX.eventually (eventually_ge_atTop r)] with u h
    unfold m
    omega
  have hLX : Tendsto (fun u=>Real.log (x u:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hX)
  filter_upwards [hLX.eventually (eventually_ge_atTop v₀),hM.eventually (eventually_ge_atTop 3),
    hM.eventually (pratt_label_marked_abel_boundary_bounded H),eventually_ge_atTop (1:ℝ)]
    with u hL hM' hBound hu
  intro A
  have hu₀ : 0<u := by linarith
  have he : A=(Finset.Ico (m u) (n u)).filter Nat.Prime :=
    pratt_label_marked_abel_window_exact u s t hu₀ ht
  rw [he]
  have Hmn : m u≤n u := Nat.succ_le_succ (Nat.floor_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hst.le hu₀.le)))
  rcases eq_or_lt_of_le Hmn with hEq|hL'
  · rw [hEq]
    simp only [Finset.Ico_self,Finset.filter_empty,Finset.sum_empty,abs_zero,zero_add]
    positivity
  · have hA := pratt_label_marked_prefix_mixture_abs F hM' hL' D hD
      (fun j hj hj' =>by
        rw [pratt_label_range_average_as_real_prefix F j (by omega)]
        apply hv₀
        have hJ : x u≤j-1 := by unfold m at hj; omega
        have hPos : (0:ℝ)<x u := by unfold m at hM'; exact_mod_cast (show 0<x u by omega)
        exact hL.trans (Real.log_le_log hPos (by exact_mod_cast hJ)))
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ hD)
    linarith only [hBound]

#print axioms pratt_label_marked_actual_abel_interval
end
end Pratt
