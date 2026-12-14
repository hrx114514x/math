import Suite.PrattResumeLabelPathTelescope
import Suite.PrattResumeLabelWassSummableSource

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelWeightedWordCost (c : ℕ→ℝ) (q : ℕ) (D : ℕ→ℝ≥0∞) (w : List ℕ) :
    ℝ≥0∞ := if prattLabelUpWord q w then
      ENNReal.ofReal (prattLabelUpWordProbability c q w)*D (w.getLastD q) else 0

theorem pratt_label_up_word_last_prime (q : ℕ) (hq : q.Prime) (w : List ℕ)
    (hw : prattLabelUpWord q w) : (w.getLastD q).Prime := by
  induction w generalizing q with
  | nil => exact hq
  | cons r w ih =>
    have hL : (r::w).getLastD q=w.getLastD r := by cases w <;> rfl
    rw [hL]
    exact ih r hw.2.1 hw.2.2

theorem pratt_label_vertices_log_upper (r : ℕ) (hr : r.Prime) :
    (vertices r:ℝ)≤(2/Real.log 2)*Real.log (r:ℝ) := by
  have HV : labelCost (fun _=>1) r=(vertices r:ℝ) := by
    rw [←pratt_down_words_label_sum,←pratt_down_words_card]
    simp
  have H := labelCost_abs_log_bound (fun _=>1) r hr (by intro q hq; norm_num)
  rwa [HV,abs_of_nonneg (Nat.cast_nonneg _)] at H

theorem pratt_label_weighted_word_cost_bound (c : ℕ→ℝ)
    (hc : ∀ q,q.Prime→0<c q) (q : ℕ) (hq : q.Prime) (D : ℕ→ℝ≥0∞) :
    (∑' w,prattLabelWeightedWordCost c q D w)≤
      ENNReal.ofReal (2/(Real.log 2*c q))*
        (∑' r : ℕ,if r.Prime then ENNReal.ofReal (Real.log (r:ℝ)*c r)*D r else 0) := by
  let F (r : ℕ) := if r.Prime then ENNReal.ofReal (Real.log (r:ℝ)*c r)*D r else 0
  let C := ENNReal.ofReal (2/(Real.log 2*c q))
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCq := hc q hq
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro U
  let W := U.filter (prattLabelUpWord q)
  let k (w : List ℕ) := w.getLastD q
  let R := W.image k
  have hMain : (∑ w∈U,prattLabelWeightedWordCost c q D w)=
      ∑ w∈W,ENNReal.ofReal (c (k w)/c q)*D (k w) := by
    unfold prattLabelWeightedWordCost
    rw [←Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    rw [pratt_label_up_word_prob_telescopes c hc q hq w (Finset.mem_filter.mp hw).2]
  rw [hMain,←Finset.sum_fiberwise_of_maps_to (fun w hw=>Finset.mem_image.mpr ⟨w,hw,rfl⟩ : ∀ w∈W,k w∈R)]
  have HR (r : ℕ) (hr : r∈R) : r.Prime := by
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hr
    exact he ▸ pratt_label_up_word_last_prime q hq w (Finset.mem_filter.mp hw).2
  calc
    _ ≤ ∑ r∈R,C*F r := by
      apply Finset.sum_le_sum
      intro r hr
      let X := W.filter (fun w=>k w=r)
      have hX : X.card≤vertices r := pratt_label_up_words_endpoint_count q r X (fun w hw=>
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2,(Finset.mem_filter.mp hw).2⟩)
      have hh : (∑ w∈X,ENNReal.ofReal (c (k w)/c q)*D (k w))=
          (X.card:ℝ≥0∞)*(ENNReal.ofReal (c r/c q)*D r) := by
        rw [Finset.sum_congr rfl (g:=fun _=>ENNReal.ofReal (c r/c q)*D r)
          (fun w hw=>by rw [(Finset.mem_filter.mp hw).2]),Finset.sum_const,nsmul_eq_mul]
      rw [hh]
      have Hx : (X.card:ℝ)≤(2/Real.log 2)*Real.log (r:ℝ) :=
        (Nat.cast_le.mpr hX).trans (pratt_label_vertices_log_upper r (HR r hr))
      have Hx' : (X.card:ℝ≥0∞)=ENNReal.ofReal (X.card:ℝ) := by simp
      unfold F C
      rw [if_pos (HR r hr),Hx']
      calc
        _ ≤ ENNReal.ofReal ((2/Real.log 2)*Real.log (r:ℝ))*(ENNReal.ofReal (c r/c q)*D r) :=
          mul_le_mul_right' (ENNReal.ofReal_le_ofReal Hx) _
        _ = _ := by
          rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤(2/Real.log 2)*Real.log (r:ℝ)),
            ←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2/(Real.log 2*c q))]
          congr 2
          field_simp [hlog.ne',hCq.ne']
          <;> ring
    _ = C*(∑ r∈R,F r) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_left' (ENNReal.sum_le_tsum R) C

theorem pratt_labels_quantile_word_budget_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ q,q.Prime→0<c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ q,q.Prime→
        (∑' w,prattLabelWeightedWordCost c q
          (fun r=>∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c r t)) w)<⊤ := by
  obtain ⟨c,hc,hTc,hSum⟩:=pratt_labels_wass_summable_source H
  exact ⟨c,hc,hTc,fun q hq=>(pratt_label_weighted_word_cost_bound c hc q hq _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSum)⟩

#print axioms pratt_label_weighted_word_cost_bound
#print axioms pratt_labels_quantile_word_budget_source
end
end Pratt
