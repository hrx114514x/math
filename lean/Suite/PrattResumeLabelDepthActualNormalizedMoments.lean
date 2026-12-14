import Suite.PrattResumeLabelDepthPrimeNormRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelPrimeEmpiricalMean (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  (∑ p∈prattLabelExpPrimeCut u,F p)/(((prattLabelExpPrimeCut u).card:ℝ):ℂ)

theorem pratt_label_prime_empirical_mean_norm (u : ℝ) (F : ℕ→ℂ) (M : ℝ)
    (hF : ∀ p∈prattLabelExpPrimeCut u,‖F p‖≤M) :
    ‖prattLabelPrimeEmpiricalMean F u‖≤M ∨ (prattLabelExpPrimeCut u)=∅ := by
  let P := prattLabelExpPrimeCut u
  by_cases hP : P=∅
  · exact Or.inr hP
  · left
    have hN : 0<(P.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
    have hS : (∑ p∈P,‖F p‖)≤(P.card:ℝ)*M :=
      (Finset.sum_le_sum hF).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
    unfold prattLabelPrimeEmpiricalMean
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
    exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using (norm_sum_le _ _).trans hS)

theorem pratt_label_depth_actual_normalized_moments (H : PrattLabelsExternalH) (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, ∀ F G : ℕ→ℂ,
      (∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) → (∀ q,q.Prime→‖G q‖≤B*Real.log (q:ℝ)) →
      ‖prattLabelPrimeEmpiricalMean (fun p=>F p/(Real.log (p:ℝ):ℂ)) u-
        prattLabelDepthMean F u‖≤K*u^(-(2/5:ℝ)) ∧
      ‖prattLabelPrimeEmpiricalMean (fun p=>F p/(Real.log (p:ℝ):ℂ)*
        star (G p/(Real.log (p:ℝ):ℂ))) u-
        (prattLabelDepthMean (fun p=>F p*star (G p)) u)/(u:ℂ)‖≤K*u^(-(2/5:ℝ)) := by
  obtain ⟨A,hA,HA⟩:=pratt_labels_depth_prime_normalization_rate H
  let J := 10*B
  let K₁ := J+B*A
  let K₂ := 2*B*J+B^2*A
  have hJ : 0≤J := by unfold J; positivity
  have hK₁ : 0<K₁ := by unfold K₁ J; positivity
  have hK₂ : 0≤K₂ := by unfold K₂; positivity
  refine ⟨K₁+K₂,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),HA,pratt_label_depth_actual_normalization_replace H B hB.le,
    pratt_labels_prime_count_real_lower H] with u hu hτ hR hN
  intro F G hF hG
  let P := prattLabelExpPrimeCut u
  let τ := u*Real.exp (-u)*(P.card:ℝ)
  let eps := u^(-(2/5:ℝ))
  let U (f : ℕ→ℂ) := prattLabelPrimeEmpiricalMean f u
  let f (p : ℕ) := F p/(Real.log (p:ℝ):ℂ)
  let g (p : ℕ) := G p/(Real.log (p:ℝ):ℂ)
  let f₀ (p : ℕ) := F p/(u:ℂ)
  let g₀ (p : ℕ) := G p/(u:ℂ)
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hNc : (P.card:ℝ)≠0 := hN₀.ne'
  have hN' : P≠∅ := by intro hP; rw [hP,Finset.card_empty,Nat.cast_zero] at hN₀; exact (lt_irrefl _ hN₀)
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 0<Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hp,hp'⟩:=Finset.mem_filter.mp hp
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hp'.pos
    have hp₁ : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
    have hh := (Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Icc.mp hp).2
    exact ⟨hp',Real.log_pos hp₁,Real.exp_le_exp.mp ((Real.exp_log hp₀).le.trans hh)⟩
  have hLog (W : ℕ→ℂ) (hW : ∀ q,q.Prime→‖W q‖≤B*Real.log (q:ℝ)) (p : ℕ) (hp : p∈P) :
      ‖W p/(Real.log (p:ℝ):ℂ)‖≤B ∧ ‖W p/(u:ℂ)‖≤B := by
    obtain ⟨hq,hL,hLu⟩:=hP p hp
    constructor
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
      exact (div_le_iff₀ hL).mpr (hW p hq)
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu₀]
      exact (div_le_iff₀ hu₀).mpr ((hW p hq).trans (mul_le_mul_of_nonneg_left hLu hB.le))
  have hD (j k : ℕ→ℂ) : ‖U j-U k‖≤(∑ p∈P,‖j p-k p‖)/(P.card:ℝ) := by
    unfold U prattLabelPrimeEmpiricalMean
    rw [←sub_div,←Finset.sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN₀]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hN₀.le
  have hRep (W : ℕ→ℂ) (hW : ∀ q,q.Prime→‖W q‖≤B*Real.log (q:ℝ)) :
      (∑ p∈P,‖W p/(Real.log (p:ℝ):ℂ)-W p/(u:ℂ)‖)/(P.card:ℝ)≤J*eps := by
    exact (hR W hW).trans ((show B*(2*Real.log u+6)/u=B*((2*Real.log u+6)/u) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (pratt_label_depth_log_normalization_power u hu) hB.le).trans_eq (by unfold J eps; ring)))
  have hFR := hRep F hF
  have hGR := hRep G hG
  have hMean : (τ:ℂ)*U f₀=prattLabelDepthMean F u := by
    unfold τ U f₀ prattLabelPrimeEmpiricalMean prattLabelDepthMean
    simp only [←Finset.sum_div]
    change ((u*Real.exp (-u)*(P.card:ℝ):ℝ):ℂ)*(((∑ p∈P,F p)/(u:ℂ))/((P.card:ℝ):ℂ))=
      (Real.exp (-u):ℂ)*(∑ p∈P,F p)
    have hNc' : (P.card:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN')))
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hu₀.ne',hNc'] <;> ring
  have hOne (b : ℂ) (M : ℝ) (hM : 0≤M) (hb : ‖b‖≤M) : ‖b-(τ:ℂ)*b‖≤M*A*eps := by
    rw [show b-(τ:ℂ)*b= (1-(τ:ℂ))*b by ring,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    change |τ-1| * ‖b‖≤_
    exact (mul_le_mul hτ hb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hfB : ‖U f₀‖≤B :=
    (pratt_label_prime_empirical_mean_norm u f₀ B (fun p hp=>(hLog F hF p hp).2)).resolve_right hN'
  have hFirst : ‖U f-prattLabelDepthMean F u‖≤K₁*eps := by
    rw [←hMean,show U f-(τ:ℂ)*U f₀=(U f-U f₀)+(U f₀-(τ:ℂ)*U f₀) by ring]
    exact (norm_add_le _ _).trans ((add_le_add ((hD f f₀).trans hFR) (hOne _ B hB.le hfB)).trans_eq
      (by unfold K₁; ring))
  let j (p : ℕ) := f p*star (g p)
  let j₀ (p : ℕ) := f₀ p*star (g₀ p)
  have hJb : ‖U j₀‖≤B^2 :=
    (pratt_label_prime_empirical_mean_norm u j₀ (B^2) (fun p hp=>by
      unfold j₀
      rw [norm_mul,norm_star,pow_two]
      exact mul_le_mul (hLog F hF p hp).2 (hLog G hG p hp).2 (norm_nonneg _) hB.le)).resolve_right hN'
  have hJJ : ‖U j-U j₀‖≤2*B*J*eps := by
    have hp (p : ℕ) (hp : p∈P) : ‖j p-j₀ p‖≤B*‖f p-f₀ p‖+B*‖g p-g₀ p‖ := by
      have he : j p-j₀ p=(f p-f₀ p)*star (g p)+f₀ p*star (g p-g₀ p) := by
        unfold j j₀
        rw [star_sub]
        ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_star,norm_star,mul_comm B]
      exact add_le_add (mul_le_mul_of_nonneg_left (hLog G hG p hp).1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hLog F hF p hp).2 (norm_nonneg _))
    refine (hD j j₀).trans ((div_le_div_of_nonneg_right (Finset.sum_le_sum hp) hN₀.le).trans ?_)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hFR hB.le) (mul_le_mul_of_nonneg_left hGR hB.le)).trans_eq (by ring)
  have hMean₂ : (τ:ℂ)*U j₀=(prattLabelDepthMean (fun p=>F p*star (G p)) u)/(u:ℂ) := by
    have hPt (p : ℕ) : j₀ p=(F p*star (G p))/(u:ℂ)^2 := by
      have hC : star (u:ℂ)=(u:ℂ) := by rw [Complex.star_def,Complex.conj_ofReal]
      unfold j₀ f₀ g₀
      have hEq : star (G p/(u:ℂ))=star (G p)/star (u:ℂ) := by
        exact map_div₀ (starRingEnd ℂ) _ _
      rw [hEq,hC]
      ring
    unfold U prattLabelPrimeEmpiricalMean prattLabelDepthMean
    simp only [hPt,←Finset.sum_div]
    change ((u*Real.exp (-u)*(P.card:ℝ):ℝ):ℂ)*(((∑ p∈P,F p*star (G p))/(u:ℂ)^2)/((P.card:ℝ):ℂ))=
      ((Real.exp (-u):ℂ)*(∑ p∈P,F p*star (G p)))/(u:ℂ)
    have hNc' : (P.card:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN')))
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hu₀.ne',hNc'] <;> ring
  have hSecond : ‖U j-(prattLabelDepthMean (fun p=>F p*star (G p)) u)/(u:ℂ)‖≤K₂*eps := by
    rw [←hMean₂,show U j-(τ:ℂ)*U j₀=(U j-U j₀)+(U j₀-(τ:ℂ)*U j₀) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hJJ (hOne _ (B^2) (sq_nonneg _) hJb)).trans_eq
      (by unfold K₂; ring))
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) (by positivity)),
    hSecond.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁.le) (by positivity))⟩

#print axioms pratt_label_depth_actual_normalized_moments
end
end Pratt
