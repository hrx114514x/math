import Suite.PrattResumeLabelDepthJointFixedPointwise
import Suite.PrattResumeLabelDepthMarginalMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelDepthJointFiberError (c : ℕ→ℝ) (T : ℝ) (p q : ℕ) : ℝ :=
  ∑' j,|prattLabelDepthRelativeOccurrence p q j-c q*prattLabelPoisson T j|

theorem pratt_labels_depth_joint_fixed_source (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (q : ℕ) :
    Tendsto (fun x : ℝ=>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
        prattLabelDepthJointFiberError c (Real.log (Real.log x)) p q)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
  let P (x : ℝ) := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let T (x : ℝ) := Real.log (Real.log x)
  let Y (x : ℝ) :=
    (∑ p∈P x,prattLabelDepthJointFiberError c (T x) p q)/(((P x).card:ℝ))
  let A (x : ℝ) := Real.sqrt (T x)*
    ((∑ p∈P x,prattLabelDepthLocalError (prattLabelProbe q) (c q) (T x) p)/(((P x).card:ℝ)))
  let B (x : ℝ) := (∑ p∈P x,|prattLabelRelativeOccurrence p q-c q|)/(((P x).card:ℝ))
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A,T,P,pratt_label_probe_tsum] using
      pratt_labels_depth_local_source H c hTc (prattLabelProbe q) (fun p _=>pratt_label_probe_le q p)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B,P,pratt_label_probe_tsum,pratt_label_probe_marginal] using
      pratt_labels_depth_marginal_mean H c hTc (prattLabelProbe q) (fun p _=>pratt_label_probe_le q p)
  have hT : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have HY (R : ℝ) (hR : 0<R) :
      ∀ᶠ x : ℝ in atTop,Y x≤(2*(2*R+1))*A x+B x+2*c q/R^2 := by
    filter_upwards [hT.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℝ)] with x hxT hx
    have hp₂ : 2∈P x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by norm_num,(Nat.le_floor_iff (by linarith)).mpr hx⟩,Nat.prime_two⟩
    have hN : 0<((P x).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨2,hp₂⟩
    have hSum := Finset.sum_le_sum (fun p (_:p∈P x)=>
      pratt_label_depth_joint_fixed_pointwise p q (T x) R (c q) hxT hR (hc q))
    change (∑ p∈P x,prattLabelDepthJointFiberError c (T x) p q)≤_ at hSum
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hSum
    refine (div_le_div_of_nonneg_right hSum hN.le).trans_eq ?_
    unfold A B
    field_simp [hN.ne']
    ring
  change Tendsto Y atTop (𝓝 0)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun x=>ha.trans_le
      (div_nonneg (Finset.sum_nonneg (fun _ _=>tsum_nonneg (fun _=>abs_nonneg _))) (Nat.cast_nonneg _)))
  · intro b hb
    let R := 1+4*c q/b
    have hR₁ : 1≤R := by unfold R; exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (hc q)) hb.le)
    have hR : 0<R := by linarith
    have hRb : 4*c q<b*R := by
      have he : b*R=b+4*c q := by unfold R; field_simp [hb.ne'] <;> ring
      rw [he]
      linarith
    have hS : 2*c q/R^2<b/2 := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos hR) (by norm_num)).mpr
      have hh : b*R≤b*R^2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hR.le (show 0≤R-1 by linarith)]) hb.le
      linarith only [hRb,hh]
    have HL := (hA.const_mul (2*(2*R+1))).add hB
    simp only [mul_zero,zero_add] at HL
    filter_upwards [HY R hR,HL.eventually (eventually_lt_nhds (by linarith : 0<b/2))] with x hx hX
    change (2*(2*R+1))*A x+B x<b/2 at hX
    exact hx.trans_lt (by linarith only [hS,hX])

#print axioms pratt_labels_depth_joint_fixed_source
end
end Pratt
