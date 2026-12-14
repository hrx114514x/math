import Suite.PrattResumeLabelDepthSmallChildActualAP
import Suite.PrattResumeLabelDepthMarkedMassTight
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_depth_small_child_weighted_bound (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ,v≤u/2→
      ∀ F : ℕ→ℝ, (∀ q,0≤F q) →
      (∑ p∈prattLabelExpPrimeCut u,
        ∑ q∈(children p).filter (fun q : ℕ=>Real.log (q:ℝ)≤v),prattLabelChildMass u q*F q)/
             ((prattLabelExpPrimeCut u).card:ℝ)≤
        K/u*(∑ q∈prattLabelExpPrimeCut v,(Real.log (q:ℝ)/((q:ℝ)-1))*F q) := by
  obtain ⟨K,hK,hKp⟩:=pratt_label_depth_small_child_actual_ap H
  refine ⟨K,hK,?_⟩
  filter_upwards [hKp,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hKp hC hu v hv F hF
  let P := prattLabelExpPrimeCut u
  let Q := prattLabelExpPrimeCut v
  have hup : 0<u := by linarith
  have hMem (q : ℕ) (hq : q.Prime) :
      q∈Q↔Real.log (q:ℝ)≤v := by
    have hq' : (0:ℝ)<q := by exact_mod_cast hq.pos
    unfold Q prattLabelExpPrimeCut
    rw [Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le,
      ←Real.log_le_log_iff hq' (Real.exp_pos _),Real.log_exp]
    simp [show 1≤q from hq.pos,hq]
  have hSum :
      (∑ p∈P,∑ q∈(children p).filter (fun q : ℕ=>Real.log (q:ℝ)≤v),prattLabelChildMass u q*F q)=
        ∑ q∈Q,((P.filter (fun p=>q∈children p)).card:ℝ)*(prattLabelChildMass u q*F q) := by
    have hS (p : ℕ) :
        (children p).filter (fun q : ℕ=>Real.log (q:ℝ)≤v)=Q.filter (fun q=>q∈children p) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · exact fun h=>⟨(hMem q (child_prime h.1)).mpr h.2,h.1⟩
      · exact fun h=>⟨h.2,(hMem q (child_prime h.2)).mp h.1⟩
    simp_rw [hS,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (∑ p∈P,∑ q∈(children p).filter (fun q : ℕ=>Real.log (q:ℝ)≤v),prattLabelChildMass u q*F q)/
    (P.card:ℝ)≤_
  rw [hSum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let R := (P.filter (fun p=>q∈children p)).card
  have hp : q.Prime := (Finset.mem_filter.mp hq).2
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hp.pos
  have hq₁ : (0:ℝ)<(q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hQ₀ : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hA := hKp q hp (((hMem q hp).mp hq).trans hv)
  calc
    _ = ((R:ℝ)/(P.card:ℝ))*((Real.log (q:ℝ)/u)*F q) := by unfold R prattLabelChildMass; ring
    _ ≤ (K/(q:ℝ))*((Real.log (q:ℝ)/u)*F q) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg (div_nonneg hQ₀ hup.le) (hF q))
    _ = K/u*((Real.log (q:ℝ)/(q:ℝ))*F q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hQ₀ hq₁ (sub_le_self _ zero_le_one)) (hF q)) (by positivity)

theorem pratt_labels_depth_small_child_mark_tail (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q) :
    let B := prattLabelNormalizedPathLength (∑' q,c q)
    ∃ K : ℝ,0<K ∧ ∀ δ : ℝ,0<δ→δ≤1/2→ ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,
        ∑ q∈(children p).filter (fun q=>prattLabelChildMass u q≤δ),
          prattLabelChildMass u q*|B q|)/((prattLabelExpPrimeCut u).card:ℝ)≤K*δ := by
  dsimp only
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  obtain ⟨K,hK,hKp⟩:=pratt_label_depth_small_child_weighted_bound H
  obtain ⟨C,hC,hCw⟩:=pratt_labels_depth_marked_mass_second_moment H c hTc hc
  let J := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  have hJ : 0≤J := add_nonneg pratt_label_mertens_error_nonneg
    (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  refine ⟨K*(C+1+J),by positivity,?_⟩
  intro δ hδ hδ'
  filter_upwards [hKp,eventually_ge_atTop (max 1 δ⁻¹)] with u hKp hu
  let v := δ*u
  have hup : 0<u := by linarith [(le_max_left (1:ℝ) δ⁻¹).trans hu]
  have hv : 1≤v := by
    have HH := mul_le_mul_of_nonneg_left ((le_max_right (1:ℝ) δ⁻¹).trans hu) hδ.le
    simpa [v,hδ.ne'] using HH
  have hV : v≤u/2 := by
    have HH := mul_le_mul_of_nonneg_right hδ' hup.le
    exact HH.trans_eq (by ring)
  have h := hKp v hV (fun q=>|B q|) (fun _=>abs_nonneg _)
  simp_rw [prattLabelChildMass,div_le_iff₀ hup]
  refine h.trans ?_
  have hX : (∑ q∈prattLabelExpPrimeCut v,(Real.log (q:ℝ)/((q:ℝ)-1))*|B q|)≤
      (C+1+J)*v := by
    refine (Finset.sum_le_sum (g:=fun q : ℕ=>Real.log (q:ℝ)/((q:ℝ)-1)*(1+(B q)^2)) ?_).trans ?_
    · intro q hq
      have hp := (Finset.mem_filter.mp hq).2
      have hq' : (1:ℝ)≤q := by exact_mod_cast hp.one_lt.le
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.log_nonneg hq') (sub_nonneg.mpr hq'))
      have H := sq_nonneg (|B q|-1/2)
      rw [show (|B q|-1/2)^2=(B q)^2-|B q|+1/4 by rw [←sq_abs (B q)]; ring] at H
      linarith only [H]
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
    have hm := (abs_le.mp (pratt_label_marked_log_mass_prefix v hv)).2
    change (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))-v≤J at hm
    have hA : (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))≤v+J := by linarith only [hm]
    have hB : J≤J*v := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hJ
    exact (add_le_add hA (hCw v hv)).trans ((add_le_add_right (add_le_add_left hB v) (C*v)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hX (by positivity)).trans_eq (by unfold v; field_simp [hup.ne']; ring)

#print axioms pratt_label_depth_small_child_weighted_bound
#print axioms pratt_labels_depth_small_child_mark_tail
end
end Pratt
