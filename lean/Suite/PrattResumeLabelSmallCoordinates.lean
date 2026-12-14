import Suite.PrattResumeLabelCoordinateSquared
import Suite.PrattResumeLabelCoordinateMean
import Suite.PrattResumeLabelPrimeGlobalLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_small_coordinate_mean_decay (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (η K : ℝ) (hη : 0<η) (hη' : η<1) (hK : 0<K)
    (hScalar : ∀ᶠ u : ℝ in atTop,
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
        (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
          ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-1+η/2)) :
    Tendsto (fun u : ℝ=>Real.log u*
      ((∑ p∈prattLabelExpPrimeCut u,∑ q∈Finset.Icc 1 ⌊u^(1-η)⌋₊,
        |prattLabelRelativeOccurrence p q-c q|)/((prattLabelExpPrimeCut u).card:ℝ))) atTop (𝓝 0) := by
  let e := η/4
  have he : 0<e := by unfold e; positivity
  have hLog := (isLittleO_log_rpow_atTop (r:=e/2) (by positivity)).bound (by norm_num : (0:ℝ)<1)
  have hT : Tendsto (fun u:ℝ=>Real.sqrt K*u^(-(e/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0<e/2)).const_mul (Real.sqrt K)
  apply squeeze_zero' (g:=fun u:ℝ=>Real.sqrt K*u^(-(e/2))) _ _ hT
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    exact mul_nonneg (Real.log_nonneg hu) (div_nonneg
      (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))) (Nat.cast_nonneg _))
  · filter_upwards [hScalar,hLog,pratt_labels_prime_count_real_lower H,
      eventually_ge_atTop (1:ℝ)] with u hScalar hLog hP hu
    let P := prattLabelExpPrimeCut u
    let S := Finset.Icc 1 ⌊u^(1-η)⌋₊
    let a (p q : ℕ) := prattLabelRelativeOccurrence p q-c q
    have hu₀ : 0<u := by linarith
    have hPC : 0<(P.card:ℝ) :=
      (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hP
    have hP' : 0<P.card := by exact_mod_cast hPC
    have hSc : (S.card:ℝ)≤u^(1-η) := by
      unfold S
      simpa only [Nat.card_Icc,add_tsub_cancel_right] using
        (Nat.floor_le (show 0≤u^(1-η) by positivity))
    have hSq : (∑ p∈P,∑ q∈S,(a p q)^2)≤(P.card:ℝ)*(K*u^(-1+η/2)) := by
      apply pratt_label_true_coordinate_squared P S (fun p hp=>(Finset.mem_filter.mp hp).2) c
      intro g hg hgS
      exact ((div_le_iff₀ hPC).mp (hScalar g hg)).trans_eq (mul_comm _ _)
    have hM := pratt_label_coordinate_mean_abs P S a (K*u^(-1+η/2)) hP' hSq
    have hSM : Real.sqrt ((S.card:ℝ)*(K*u^(-1+η/2)))≤Real.sqrt K*u^(-e) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hSc (by positivity))).trans_eq ?_
      have hep : u^(1-η)*(K*u^(-1+η/2))=K*u^(-(η/2)) := by
        calc
          _ = K*(u^(1-η)*u^(-1+η/2)) := by ring
          _ = _ := by rw [←Real.rpow_add hu₀,show 1-η+(-1+η/2)= -(η/2) by ring]
      rw [hep,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (u^(-(η/2))),←Real.rpow_mul hu₀.le]
      congr 1
      unfold e
      ring
    have hLog' : Real.log u≤u^(e/2) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu),
        abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hLog
    change Real.log u*((∑ p∈P,∑ q∈S,|a p q|)/(P.card:ℝ))≤_
    calc
      _ ≤ Real.log u*(Real.sqrt K*u^(-e)) := mul_le_mul_of_nonneg_left
        (hM.trans hSM) (Real.log_nonneg hu)
      _ ≤ u^(e/2)*(Real.sqrt K*u^(-e)) := mul_le_mul_of_nonneg_right hLog' (by positivity)
      _ = _ := by
        calc
          _ = Real.sqrt K*(u^(e/2)*u^(-e)) := by ring
          _ = _ := by rw [←Real.rpow_add hu₀,show e/2+ -e= -(e/2) by ring]

#print axioms pratt_label_small_coordinate_mean_decay
end
end Pratt
