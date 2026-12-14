import Suite.PrattResumeLabelCoordinateMean
import Suite.PrattResumeLabelPrimeGlobalLower
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_log_small_power_decay (f : ℝ→ℝ) (A r : ℝ) (hA : 0≤A) (hr : 0<r)
    (h : ∀ᶠ u : ℝ in atTop,0≤f u ∧ f u≤A*u^(-r)) :
    Tendsto (fun u=>Real.log u*f u) atTop (𝓝 0) := by
  have hLog := (isLittleO_log_rpow_atTop (r:=r/2) (by positivity)).bound (by norm_num : (0:ℝ)<1)
  have hT : Tendsto (fun u:ℝ=>A*u^(-(r/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0<r/2)).const_mul A
  apply squeeze_zero' (g:=fun u:ℝ=>A*u^(-(r/2))) _ _ hT
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with u h hu
    exact mul_nonneg (Real.log_nonneg hu) h.1
  · filter_upwards [h,hLog,eventually_ge_atTop (1:ℝ)] with u h hLog hu
    have hu₀ : 0<u := by linarith
    have hL : Real.log u≤u^(r/2) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu),
        abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hLog
    calc
      _ ≤ Real.log u*(A*u^(-r)) := mul_le_mul_of_nonneg_left h.2 (Real.log_nonneg hu)
      _ ≤ u^(r/2)*(A*u^(-r)) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = A*(u^(r/2)*u^(-r)) := by ring
      _ = _ := by rw [←Real.rpow_add hu₀,show r/2+ -r= -(r/2) by ring]

theorem pratt_label_signed_total_mean_decay (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (K : ℝ) (hK : 0<K)
    (hScalar : ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,|labelCost (fun _=>1) p/Real.log (p:ℝ)-(∑' q,c q)|^2)/
        ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-(1/2:ℝ))) :
    Tendsto (fun u : ℝ=>Real.log u*
      ((∑ p∈prattLabelExpPrimeCut u,|labelCost (fun _=>1) p/Real.log (p:ℝ)-(∑' q,c q)|)/
        ((prattLabelExpPrimeCut u).card:ℝ))) atTop (𝓝 0) := by
  apply pratt_label_log_small_power_decay _ (Real.sqrt K) (1/4) (Real.sqrt_nonneg _) (by norm_num)
  filter_upwards [hScalar,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hScalar hP hu
  let P := prattLabelExpPrimeCut u
  have hu₀ : 0<u := by linarith
  have hPC : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hP
  have hP' : 0<P.card := by exact_mod_cast hPC
  let f (p q : ℕ) := labelCost (fun _=>1) p/Real.log (p:ℝ)-(∑' q,c q)
  have hpos : 0≤(∑ p∈P,|f p 0|)/(P.card:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hPC.le
  have hSq : (∑ p∈P,∑ q∈({0}:Finset ℕ),(f p q)^2)≤(P.card:ℝ)*(K*u^(-(1/2:ℝ))) := by
    have hh := (div_le_iff₀ hPC).mp hScalar
    simp only [Finset.sum_singleton]
    simpa only [sq_abs,mul_comm (P.card:ℝ),f] using hh
  have hM := pratt_label_coordinate_mean_abs P {0} f _ hP' hSq
  change 0≤(∑ p∈P,|f p 0|)/(P.card:ℝ) ∧ (∑ p∈P,|f p 0|)/(P.card:ℝ)≤_
  refine ⟨hpos,?_⟩
  simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul] at hM
  refine hM.trans_eq ?_
  rw [Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (u^(-(1/2:ℝ))),←Real.rpow_mul hu₀.le]
  congr 1
  norm_num

#print axioms pratt_label_signed_total_mean_decay
end
end Pratt
