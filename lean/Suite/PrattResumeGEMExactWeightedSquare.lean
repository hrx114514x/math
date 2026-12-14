import Suite.PrattResumeBinaryActualGEM
import Suite.PrattResumeLabelDepthFiniteContraction

namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_iid_real_coordinates (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun n : ℕ=>fun x : ℕ→ℝ=>x n) (Measure.infinitePi (fun _ : ℕ=>ν)) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S E hE
  rw [show (⋂ i∈S,(fun U : ℕ→ℝ=>U i) ⁻¹' E i)=Set.pi (↑S : Set ℕ) E from by
     ext U; simp [Set.mem_pi]]
  rw [Measure.infinitePi_pi _ hE]
  apply Finset.prod_congr rfl
  intro i hi
  exact (congrArg (fun m : Measure ℝ=>m (E i)) (pratt_iid_coordinate_map ν i).symm).trans
    (Measure.map_apply (measurable_pi_apply i) (hE i hi))

theorem pratt_gem_iid_weighted_sq_exact (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : PrattCenteredLaw ν) :
    Integrable (fun x=>(∑' n,prattLabelStickWeight x.1 n*x.2 n)^2) (prattGEMMarkedProduct ν) ∧
      (∫ x, (∑' n,prattLabelStickWeight x.1 n*x.2 n)^2 ∂prattGEMMarkedProduct ν)
      = (1/2)*(∫ z : ℝ,z^2 ∂ν) := by
  let V := Measure.infinitePi (fun _ : ℕ=>ν)
  let E := ∫ z : ℝ,z^2 ∂ν
  let M := prattGEMMarkedProduct ν
  let X n (x : (ℕ→ℝ)×(ℕ→ℝ)) := prattLabelStickWeight x.1 n*x.2 n
  let Y n (x : (ℕ→ℝ)×(ℕ→ℝ)) := prattLabelStickWeight x.1 n*x.2 n^2
  have iW (n : ℕ) : Integrable (fun U=>prattLabelStickWeight U n) prattWalkUniformProduct := by
    simpa only [pow_one] using pratt_label_stick_weight_power_integrable n 1
  have iY (n : ℕ) : Integrable (Y n) M :=
    pratt_integrable_preserving_comp (pratt_gem_mark_product_preserving ν n) ((iW n).mul_prod hν.2.1)
  have nnY (n : ℕ) : ∀ᵐ x ∂M, 0≤Y n x := by
    have h : MeasurePreserving (Prod.fst : (ℕ→ℝ)×(ℕ→ℝ)→(ℕ→ℝ)) M prattWalkUniformProduct :=
      ⟨measurable_fst,by simp [M,prattGEMMarkedProduct]⟩
    exact (h.quasiMeasurePreserving.ae (pratt_label_stick_weight_bounds n)).mono fun x hx=>mul_nonneg hx.1 (sq_nonneg _)
  have eY (n : ℕ) : (∫ x,‖Y n x‖ ∂M)=(1/2:ℝ)^(n+1)*E := by
    calc
      _ = ∫ x,Y n x ∂M := integral_congr_ae ((nnY n).mono fun x hx=>Real.norm_of_nonneg hx)
      _ = ∫ x : (ℕ→ℝ)×ℝ,prattLabelStickWeight x.1 n*x.2^2 ∂prattWalkUniformProduct.prod ν :=
        pratt_integral_preserving_comp (pratt_gem_mark_product_preserving ν n)
          ((iW n).mul_prod hν.2.1).aestronglyMeasurable
      _ = _ := by
        rw [integral_prod_mul (fun U=>prattLabelStickWeight U n) (fun z : ℝ=>z^2)]
        congr 1
        have h := (pratt_label_stick_moments n 1).2
        norm_num at h ⊢
        exact h
  have b := pratt_label_absolute_error_converges M Y iY (by
    simp_rw [eY,pow_succ]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right _).mul_right _)
  let F (N : ℕ) (x : (ℕ→ℝ)×(ℕ→ℝ)) := (∑ n∈Finset.range N,X n x)^2
  have mz (n : ℕ) : Measurable (X n) :=
    ((pratt_label_stick_weight_measurable n).comp measurable_fst).mul
      ((measurable_pi_apply n).comp measurable_snd)
  have mf (N : ℕ) : Measurable (F N) :=
    ((Finset.range N).measurable_sum (fun i _=>mz i)).pow_const 2
  have hF (N : ℕ) : ∀ᵐ x ∂M, ‖F N x‖≤∑' n,Y n x := by
    have h : MeasurePreserving (Prod.fst : (ℕ→ℝ)×(ℕ→ℝ)→(ℕ→ℝ)) M prattWalkUniformProduct :=
      ⟨measurable_fst,by simp [M,prattGEMMarkedProduct]⟩
    filter_upwards [h.quasiMeasurePreserving.ae pratt_walk_uniform_ae,b.1] with x hu hS
    have nn (n : ℕ) : 0≤prattLabelStickWeight x.1 n :=
      (pratt_label_stick_finite_mass x.1 hu n).2.1.1.le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (∑ n∈Finset.range N,prattLabelStickWeight x.1 n)*(∑ n∈Finset.range N,Y n x) :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _=>nn i)
          (fun i _=>mul_nonneg (nn i) (sq_nonneg _)) (fun i _=>by unfold X Y; ring)
      _ ≤ _ := by
        have hsum : 0≤∑ n∈Finset.range N,Y n x :=
          Finset.sum_nonneg fun n _=>mul_nonneg (nn n) (sq_nonneg _)
        apply le_trans (mul_le_of_le_one_left hsum (pratt_label_stick_finite_mass x.1 hu N).2.2.le)
        exact hS.1.of_norm.sum_le_tsum _ (fun n _=>mul_nonneg (nn n) (sq_nonneg _))
  have hlim : ∀ᵐ x ∂M, Tendsto (fun n=>F n x) atTop (𝓝 ((∑' n,X n x)^2)) :=
    (pratt_gem_weighted_marks_abs_summable ν hν.1).mono
      (fun x hx=>hx.of_norm.hasSum.tendsto_sum_nat.pow 2)
  have actual := tendsto_integral_of_dominated_convergence (fun x=>∑' n,Y n x)
    (fun n=>(mf n).aestronglyMeasurable) b.2.1 hF hlim
  have finite (N : ℕ) : (∫ x,F N x ∂M) =
      ∫ U, ∑ n∈Finset.range N,prattLabelStickWeight U n^2*E ∂prattWalkUniformProduct := by
    unfold M prattGEMMarkedProduct
    rw [integral_prod _ (b.2.1.mono' (mf N).aestronglyMeasurable (hF N))]
    apply integral_congr_ae
    exact ae_of_all _ fun U=>pratt_label_independent_mark_contraction V (Finset.range N)
      (fun n x=>x n) (prattLabelStickWeight U)
      (fun i _=>pratt_integrable_preserving_comp ⟨measurable_pi_apply i,pratt_iid_coordinate_map ν i⟩ hν.1)
      (fun i _=>pratt_integrable_preserving_comp ⟨measurable_pi_apply i,pratt_iid_coordinate_map ν i⟩ hν.2.1)
      (fun i _=>(pratt_integral_preserving_comp
        ⟨measurable_pi_apply i,pratt_iid_coordinate_map ν i⟩ hν.1.aestronglyMeasurable).trans hν.2.2)
      (fun i _ j _ ne=>(pratt_iid_real_coordinates ν).indepFun ne) |>.trans
        (Finset.sum_congr rfl fun i _=>congrArg (fun s=>prattLabelStickWeight U i^2*s)
          (pratt_integral_preserving_comp ⟨measurable_pi_apply i,pratt_iid_coordinate_map ν i⟩
            hν.2.1.aestronglyMeasurable))
  have each (N : ℕ) : (∫ x,F N x ∂M) = ∑ n∈Finset.range N,(1/3:ℝ)^(n+1)*E := by
    rw [finite,integral_finset_sum _ (fun n _=>(pratt_label_stick_weight_power_integrable n 2).mul_const E)]
    exact Finset.sum_congr rfl fun n _=> by
      rw [integral_mul_const]
      congr 1
      have h := (pratt_label_stick_moments n 2).2
      norm_num at h ⊢
      exact h
  have has : HasSum (fun n=>(1/3:ℝ)^(n+1)) (1/2) := by
    have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)<1)).mul_right (1/3:ℝ)
    simpa only [←pow_succ,show (1-(1/3:ℝ))⁻¹*(1/3)=1/2 by norm_num] using g
  rw [funext each] at actual
  refine ⟨?_,tendsto_nhds_unique actual (has.mul_right E).tendsto_sum_nat⟩
  have hd : ∀ᵐ x ∂M,∀ n,‖F n x‖≤∑' k,Y k x := ae_all_iff.mpr hF
  refine b.2.1.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n=>(mf n).aestronglyMeasurable) hlim) ?_
  filter_upwards [hd,hlim] with x hb hx
  have hxn : Tendsto (fun n : ℕ=>‖F n x‖) atTop
      (𝓝 ‖(∑' n,X n x)^2‖) := hx.norm
  have hb' : ∀ᶠ n : ℕ in atTop, ‖F n x‖≤∑' k,Y k x := Filter.Eventually.of_forall hb
  exact le_of_tendsto hxn hb'

#print axioms pratt_gem_iid_weighted_sq_exact
end
end Pratt
