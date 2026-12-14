import Suite.PrattResumeLabelLargeTailSource
import Suite.PrattResumeLabelRenewalMassLimit
import Suite.PrattResumeLabelParentBalanceSource

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- One canonical mean measure works for all epsilon, with the original
real cutoff z≥3 and the literal reciprocal-log model on primes. -/
theorem pratt_labels_sharp_tail_all_eps (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      (∀ q,c q=(∑' r,if q∈children r then c r else 0)) ∧
      ∀ ε : ℝ,0<ε→∃ K : ℝ,0<K ∧ ∀ z : ℝ,3≤z →
        Summable (fun q : ℕ=>if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
        (∑' q : ℕ,if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)≤
          K*(Real.log z)^(-(3/2:ℝ)+ε) := by
  obtain ⟨L,hL,c,hC,hP,hSum,hL1,hBalance⟩:=pratt_labels_parent_balance_source H (1/4) (by norm_num) (by norm_num)
  have hTc := pratt_label_mass_limit_from_l1 (1/4) L (by norm_num) c hL1
  refine ⟨c,hC,hP,hSum,hTc,hBalance,?_⟩
  intro ε hε
  let b := max (1/4:ℝ) (1/2-ε/2)
  have hb : 0<b := (by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _)
  have hb' : b<1/2 := max_lt (by norm_num) (by linarith)
  have hbe : (-1-b:ℝ)≤-(3/2:ℝ)+ε := by have H := le_max_right (1/4:ℝ) (1/2-ε/2); unfold b; linarith
  obtain ⟨K,Z₀,hK,hZ₀,c',hC',hP',hSum',hTc',HT⟩:=pratt_labels_large_tail_source H b hb hb'
  have hId : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  let v := -(3/2:ℝ)+ε
  let M : ℝ := ∑' q : ℕ, (c q + prattLabelRootModel q)
  let m := min ((Real.log 3)^v) (Z₀^v)
  have hM : 0≤M := tsum_nonneg (fun q=>add_nonneg (hC q) (pratt_label_root_model_nonneg q))
  have hZp : 0<Z₀ := by linarith
  have hLp : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hm : 0<m := lt_min (Real.rpow_pos_of_pos hLp _) (Real.rpow_pos_of_pos hZp _)
  refine ⟨K+M/m,by positivity,?_⟩
  intro z hz
  let Z := Real.log z
  let W (q : ℕ) := if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0
  have hz₀ : 0<z := by linarith
  have hZ : 0<Z := Real.log_pos (by linarith)
  have Hdom (q : ℕ) : W q≤c q+prattLabelRootModel q := by
    unfold W
    split
    · refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (hC q),abs_of_nonneg (pratt_label_root_model_nonneg q)]
    · exact add_nonneg (hC q) (pratt_label_root_model_nonneg q)
  have HW : Summable W := Summable.of_nonneg_of_le
    (fun q=>by unfold W; split <;> positivity) Hdom (hSum.add pratt_label_root_model_summable)
  have HB : (∑' q,W q)≤M := HW.tsum_le_tsum Hdom (hSum.add pratt_label_root_model_summable)
  refine ⟨HW,?_⟩
  change (∑' q,W q)≤(K+M/m)*Z^v
  by_cases hLarge : Z₀≤Z
  · have HT' := (HT Z hLarge).2
    have hE : Real.exp Z=z := Real.exp_log hz₀
    rw [hE] at HT'
    have hZ₁ : 1≤Z := by linarith
    exact HT'.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ₁ hbe) hK.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hM hm.le)) (Real.rpow_nonneg hZ.le _)))
  · have hZL : Real.log 3≤Z := Real.log_le_log (by norm_num) hz
    have Hm : m≤Z^v := by
      by_cases hv : 0≤v
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hLp.le hZL hv)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hZ (le_of_not_ge hLarge) (le_of_not_ge hv))
    refine HB.trans ?_
    calc
      M = (M/m)*m := by field_simp [hm.ne']
      _ ≤ (M/m)*Z^v := mul_le_mul_of_nonneg_left Hm (div_nonneg hM hm.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (Real.rpow_nonneg hZ.le _)

#print axioms pratt_labels_sharp_tail_all_eps
end
end Pratt
