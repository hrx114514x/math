import Suite.PrattResumeLabelDepthMomentSource
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

def prattLabelPrimeEmpiricalCov (F G : ℕ→ℂ) (u : ℝ) : ℂ :=
  prattLabelPrimeEmpiricalMean (fun p=>F p*star (G p)) u-
    prattLabelPrimeEmpiricalMean F u*star (prattLabelPrimeEmpiricalMean G u)

theorem pratt_labels_depth_phase_covariance (H : PrattLabelsExternalH) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→7/8≤z.re→7/8≤w.re →
      ∀ g h : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelPrimeEmpiricalCov (prattLabelDepthRootPhase z g) (prattLabelDepthRootPhase w h) u-
        prattLabelDepthAmplitude z g*prattLabelDepthAmplitude (star w) h*
          (u:ℂ)^(z+star w-2)*(prattLabelDepthMixedKernel z (star w)-1)‖≤K*u^(-(2/5:ℝ)) := by
  obtain ⟨J,hJ,HJ⟩:=pratt_labels_depth_prime_phase_moments H
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  refine ⟨J*(1+2*B+J),by positivity,?_⟩
  filter_upwards [HJ,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u HJu hN hu
  intro z w hz hw hZ hW g h hg hh
  let P := prattLabelExpPrimeCut u
  let F := prattLabelDepthRootPhase z g
  let G := prattLabelDepthRootPhase w h
  let A := prattLabelDepthAmplitude z g*(u:ℂ)^(z-1)
  let C := prattLabelDepthAmplitude w h*(u:ℂ)^(w-1)
  let D := prattLabelDepthAmplitude z g*prattLabelDepthAmplitude (star w) h*(u:ℂ)^(z+star w-2)
  let V := prattLabelDepthMixedKernel z (star w)
  let M := fun f=>prattLabelPrimeEmpiricalMean f u
  let e := u^(-(2/5:ℝ))
  have he : 0≤e := by unfold e; positivity
  have hu₀ : 0<u := by linarith
  have he₁ : e≤1 := by
    unfold e
    exact Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
  have hN₀ : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hN' : P≠∅ := by intro he; rw [he,Finset.card_empty,Nat.cast_zero] at hN₀; linarith
  have hLp (p : ℕ) (hp : p∈P) : p.Prime ∧ 0<Real.log (p:ℝ) := by
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨h,Real.log_pos (by exact_mod_cast h.one_lt)⟩
  have hFn : ‖M F‖≤B := (pratt_label_prime_empirical_mean_norm u F B (fun p hp=>by
    obtain ⟨hp',hl⟩:=hLp p hp
    have H := (pratt_label_depth_generating_bound z hz g hg p hp').trans (pratt_label_vertices_log_upper p hp')
    unfold F prattLabelDepthRootPhase
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
    exact (div_le_iff₀ hl).mpr H)).resolve_right hN'
  have hGn : ‖M G‖≤B := (pratt_label_prime_empirical_mean_norm u G B (fun p hp=>by
    obtain ⟨hp',hl⟩:=hLp p hp
    have H := (pratt_label_depth_generating_bound w hw h hh p hp').trans (pratt_label_vertices_log_upper p hp')
    unfold G prattLabelDepthRootPhase
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
    exact (div_le_iff₀ hl).mpr H)).resolve_right hN'
  obtain ⟨hF,hFG⟩:=HJu z w hz hw hZ hW g h hg hh
  have hG := (HJu w w hw hw hW hW h h hh hh).1
  change ‖M F-A‖≤J*e at hF
  change ‖M G-C‖≤J*e at hG
  have hFG' : ‖M (fun p=>F p*star (G p))-D*V‖≤J*e := by
    simpa only [M,F,G,D,V,mul_assoc,mul_comm,mul_left_comm,e] using hFG
  have hA : ‖A‖≤B+J := by
    have H := (norm_sub_le_norm_sub_add_norm_sub A (M F) 0)
    rw [sub_zero,sub_zero,norm_sub_rev] at H
    exact H.trans ((add_le_add hF hFn).trans (by linarith [mul_le_mul_of_nonneg_left he₁ hJ.le]))
  have hD : A*star C=D := by
    unfold A C D
    rw [star_mul,pratt_label_depth_cpow_star hu₀.le,star_sub,star_one,←pratt_label_depth_amplitude_conj]
    rw [show z+star w-2=(z-1)+(star w-1) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu₀.ne')]
    ring
  have hE : ‖M F*star (M G)-D‖≤(2*B+J)*J*e := by
    rw [←hD,show M F*star (M G)-A*star C=(M F-A)*star (M G)+A*star (M G-C) by
      rw [star_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_star,norm_star]
    exact (add_le_add (mul_le_mul hF hGn (norm_nonneg _) (by positivity))
      (mul_le_mul hA hG (norm_nonneg _) (by positivity))).trans_eq (by ring)
  change ‖(M (fun p=>F p*star (G p))-M F*star (M G))-D*(V-1)‖≤_
  rw [show (M (fun p=>F p*star (G p))-M F*star (M G))-D*(V-1)=
    (M (fun p=>F p*star (G p))-D*V)-(M F*star (M G)-D) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hFG' hE).trans_eq (by unfold e; ring))

#print axioms pratt_labels_depth_phase_covariance
end
end Pratt
