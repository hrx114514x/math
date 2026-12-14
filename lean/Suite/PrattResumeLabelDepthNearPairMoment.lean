import Suite.PrattResumeLabelDepthNearAll
import Suite.PrattResumeLabelDepthPairBetaApprox
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelDepthNearPairCoeff (z w : ℂ) (g h : ℕ→ℝ) : ℂ :=
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  let C := prattLabelDepthLeadingCoefficient z F
  let D := star (prattLabelDepthLeadingCoefficient w G)
  (D*C)*(Complex.Gamma (1+star w)*Complex.Gamma (1+z)/
    Complex.Gamma (1+star w+z))

/-- The real-cutoff double sum in §6 and §8: literal ordered prime pairs and
the exact Beta/Gamma coefficient, with the original u^(2-a) bound. -/
theorem pratt_labels_depth_near_pair_model (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ u≥1, ∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→7/8≤z.re→7/8≤w.re →
      ∀ g h : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊
          (prattLabelDepthGenerating z g) (prattLabelDepthGenerating w h)-
        prattLabelDepthNearPairCoeff z w g h*(u:ℂ)^(star w+z)‖≤K*u^(8/5:ℝ) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨A,hA,HA⟩:=pratt_label_depth_model_variation B hB
  obtain ⟨L,hL,HL⟩:=pratt_labels_depth_near_all_model H
  refine ⟨4*L*A+4*L^2,by positivity,?_⟩
  intro u hu z w hz hw hZ hW g h hg hh
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  let C := prattLabelDepthLeadingCoefficient z F
  let D := star (prattLabelDepthLeadingCoefficient w G)
  let J := L*(1+u)^(3/5:ℝ)
  have hu₀ : 0<u := by linarith
  have hJ : 0≤J := by unfold J; positivity
  have hwR : (star w).re=w.re := by
    rw [Complex.star_def]
    exact Complex.conj_re w
  have hw₀ : 0<(star w).re := by rw [hwR]; linarith
  have hz₀ : 0<z.re := by linarith
  have hF₀ (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hCX : ‖C‖≤L ∧ ∀ v≥0,‖prattLabelDepthModel F v-C*(v:ℂ)^z‖≤L*(1+v)^(3/5:ℝ) :=
    HL z hz hZ g hg
  have hDX := HL w hw hW h hh
  have hC (v : ℝ) (hv : v∈Icc 0 u) : ‖prattLabelDepthModel F v-C*(v:ℂ)^z‖≤J :=
    (hCX.2 v hv.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hv.1]) (by linarith [hv.2]) (by norm_num)) hL.le)
  have hD (v : ℝ) (hv : v∈Icc 0 u) :
      ‖star (prattLabelDepthModel G v)-D*(v:ℂ)^(star w)‖≤J := by
    have he : star (prattLabelDepthModel G v)-D*(v:ℂ)^(star w)=
        star (prattLabelDepthModel G v-prattLabelDepthLeadingCoefficient w G*(v:ℂ)^w) := by
      rw [star_sub,star_mul,pratt_label_depth_cpow_star hv.1,mul_comm]
    rw [he,norm_star]
    exact (hDX.2 v hv.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hv.1]) (by linarith [hv.2]) (by norm_num)) hL.le)
  have hMain := pratt_label_depth_pair_beta_approx u hu₀ F G (star w) z D C hw₀ hz₀ J J hJ hJ hD hC
  have hJb : J≤2*L*u^(3/5:ℝ) := by
    have hV : (1+u)^(3/5:ℝ)≤(2*u)^(3/5:ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hT : (2:ℝ)^(3/5:ℝ)≤2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (3/5:ℝ)≤1)
    unfold J
    refine (mul_le_mul_of_nonneg_left hV hL.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu₀.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (by positivity)) hL.le).trans_eq (by ring)
  have hV := HA u hu₀.le F hF₀
  have hV' : (∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖)≤2*A*u :=
    hV.trans (by nlinarith only [mul_nonneg hA.le (show 0≤u-1 by linarith)])
  have hTerm1 : J*(∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖)≤
      (4*L*A)*u^(8/5:ℝ) := by
    refine (mul_le_mul hJb hV' (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by positivity)).trans_eq ?_
    rw [show (8/5:ℝ)=3/5+1 by norm_num,Real.rpow_add hu₀,Real.rpow_one]
    ring
  have hW₁ : (star w).re≤1 := by
    rw [hwR]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hw)
  have hU : u^(star w).re≤u := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hW₁
  have hDiv : J*u^(star w).re/(star w).re≤ (2*L*u^(3/5:ℝ)*u)*2 := by
    have ht : J*u^(star w).re≤2*L*u^(3/5:ℝ)*u :=
      mul_le_mul hJb hU (by positivity) (by positivity)
    have hDen : (1/2:ℝ)≤(star w).re := by rw [hwR]; linarith
    exact ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen).trans
      (div_le_div_of_nonneg_right ht (by norm_num))).trans_eq (by ring)
  have hDZ : ‖D*star w‖≤L := by
    unfold D
    rw [norm_mul,norm_star,norm_star]
    exact (mul_le_mul hDX.1 hw (norm_nonneg _) hL.le).trans_eq (mul_one L)
  have hTerm2 : ‖D*star w‖*(J*u^(star w).re/(star w).re)≤(4*L^2)*u^(8/5:ℝ) := by
    refine (mul_le_mul hDZ hDiv (by positivity) hL.le).trans_eq ?_
    rw [show (8/5:ℝ)=3/5+1 by norm_num,Real.rpow_add hu₀,Real.rpow_one]
    ring
  exact hMain.trans ((add_le_add hTerm1 hTerm2).trans_eq (by ring))

#print axioms pratt_labels_depth_near_pair_model
end
end Pratt
