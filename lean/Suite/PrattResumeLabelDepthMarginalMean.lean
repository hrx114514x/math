import Suite.PrattResumeLabelPrincipalFinal
import Suite.PrattResumeLabelCoordinateMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_labels_depth_marginal_mean (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    Tendsto (fun x : ℝ =>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
        |labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c',hC,hP,hSum,hPos,hTc',hScalar,hL1⟩:=pratt_labels_principal_source H
  have he : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  obtain ⟨K,hK,HK⟩:=(hScalar (1/2) (by norm_num)).1
  have hD : Tendsto (fun x : ℝ=>Real.sqrt K*(Real.log x)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul (Real.sqrt K)).comp
        Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg
    (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (Nat.cast_nonneg _))) ?_ hD
  filter_upwards [HK,(Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))),
    eventually_ge_atTop (2:ℝ)] with x HH hL hx
  let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let f (p : ℕ) := labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)
  have h₂ : 2∈P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num,
    (Nat.le_floor_iff (by linarith)).mpr hx⟩,Nat.prime_two⟩
  have hN : 0<P.card := Finset.card_pos.mpr ⟨2,h₂⟩
  have hN₀ : 0<(P.card:ℝ) := by exact_mod_cast hN
  have hS (p : ℕ) : f p^2=|f p|^2 := (sq_abs _).symm
  have hSq : (∑ p∈P,∑ q∈({0}:Finset ℕ),(f p)^2)≤(P.card:ℝ)*(K*(Real.log x)^(-(1/2:ℝ))) := by
    have H₀ := HH g hg
    change (∑ p∈P,|f p|^2)/(P.card:ℝ)≤_ at H₀
    have h := (div_le_iff₀ hN₀).mp H₀
    simpa only [Finset.sum_singleton,hS,mul_comm (P.card:ℝ),show (-1:ℝ)+1/2= -(1/2:ℝ) by norm_num] using h
  have H₀ := pratt_label_coordinate_mean_abs P {0} (fun p _=>f p) _ hN hSq
  simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul] at H₀
  refine H₀.trans_eq ?_
  rw [Real.sqrt_mul hK.le,Real.sqrt_eq_rpow ((Real.log x)^(-(1/2:ℝ))),
    ←Real.rpow_mul (by linarith : 0≤Real.log x)]
  congr 1
  norm_num

#print axioms pratt_labels_depth_marginal_mean
end
end Pratt
