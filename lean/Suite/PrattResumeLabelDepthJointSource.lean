import Suite.PrattResumeLabelDepthJointTotalMass
import Suite.PrattResumeLabelDepthMarginalSigned
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2100000

/-- Original Eq. (joint) on the actual pairs of depth and terminal prime,
with the manuscript's c and the true Poisson law. -/
theorem pratt_labels_depth_joint_source (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hC : Summable c)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) :
    Tendsto (fun x : ℝ=>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
        ∑' q,prattLabelDepthJointFiberError c (Real.log (Real.log x)) p q)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
  let P (x : ℝ) := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let T (x : ℝ) := Real.log (Real.log x)
  let Y (x : ℝ) := (∑ p∈P x,∑' q,prattLabelDepthJointFiberError c (T x) p q)/((P x).card:ℝ)
  let J (q : ℕ) (x : ℝ) := (∑ p∈P x,prattLabelDepthJointFiberError c (T x) p q)/((P x).card:ℝ)
  let A (q : ℕ) (x : ℝ) := (∑ p∈P x,prattLabelRelativeOccurrence p q)/((P x).card:ℝ)
  let B (x : ℝ) := (∑ p∈P x,labelCost (fun _=>1) p/Real.log (p:ℝ))/((P x).card:ℝ)
  let C := ∑' q,c q
  have hJ (q : ℕ) : Tendsto (J q) atTop (𝓝 0) :=
    pratt_labels_depth_joint_fixed_source H c hc hTc q
  have hA (q : ℕ) : Tendsto (A q) atTop (𝓝 (c q)) := by
    simpa only [A,P,pratt_label_probe_tsum,pratt_label_probe_marginal] using
      pratt_labels_depth_marginal_signed H c hTc (prattLabelProbe q) (fun p _=>pratt_label_probe_le q p)
  have hB : Tendsto B atTop (𝓝 C) := by
    simpa only [B,P,C,one_mul] using
      pratt_labels_depth_marginal_signed H c hTc (fun _=>1) (fun _ _=>by norm_num)
  have hT : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hY (Q : Finset ℕ) : ∀ᶠ x : ℝ in atTop,
      Y x≤(∑ q∈Q,J q x)+(B x-∑ q∈Q,A q x)+(C-∑ q∈Q,c q) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (0:ℝ)),eventually_ge_atTop (2:ℝ)] with x htx hx
    have hp₂ : 2∈P x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by norm_num,(Nat.le_floor_iff (by linarith)).mpr hx⟩,Nat.prime_two⟩
    have hN : 0<((P x).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨2,hp₂⟩
    have hSum := Finset.sum_le_sum (fun p (_:p∈P x)=>
      pratt_label_depth_joint_all_tail_bound c hc hC (T x) htx p Q)
    change (∑ p∈P x,∑' q,prattLabelDepthJointFiberError c (T x) p q)≤_ at hSum
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hSum
    refine (div_le_div_of_nonneg_right hSum hN.le).trans_eq ?_
    unfold J A B C
    rw [Finset.sum_comm (s:=P x) (t:=Q),
      Finset.sum_comm (s:=P x) (t:=Q),Finset.sum_const,nsmul_eq_mul,
      ←Finset.sum_div,←Finset.sum_div]
    field_simp [hN.ne']
    <;> ring
  change Tendsto Y atTop (𝓝 0)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun x=>ha.trans_le
      (div_nonneg (Finset.sum_nonneg (fun _ _=>tsum_nonneg (fun _=>tsum_nonneg
        (fun _=>abs_nonneg _)))) (Nat.cast_nonneg _)))
  · intro b hb
    obtain ⟨Q,HQ⟩ := eventually_atTop.mp
      (hC.hasSum.eventually (eventually_gt_nhds (show C-b/4<C by linarith)))
    have hTail : 2*(C-∑ q∈Q,c q)<b := by linarith [HQ Q le_rfl]
    have hJQ : Tendsto (fun x=>∑ q∈Q,J q x) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using (tendsto_finset_sum Q (fun q _=>hJ q))
    have hAQ : Tendsto (fun x=>∑ q∈Q,A q x) atTop (𝓝 (∑ q∈Q,c q)) :=
      tendsto_finset_sum Q (fun q _=>hA q)
    have HT := ((hJQ.add (hB.sub hAQ)).add_const (C-∑ q∈Q,c q))
    have hLim : (0:ℝ)+(C-∑ q∈Q,c q)+(C-∑ q∈Q,c q)<b := by linarith
    filter_upwards [hY Q,HT.eventually (eventually_lt_nhds hLim)] with x hx hX
    exact hx.trans_lt hX

#print axioms pratt_labels_depth_joint_source
end
end Pratt
