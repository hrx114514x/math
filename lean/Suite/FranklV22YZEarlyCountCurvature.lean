import Suite.FranklV22YZEarlyMoment
import Suite.FranklV22YZEarlyTangent
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
namespace FranklV22YZEarlyCountCurvature
open Real Set

noncomputable def KL (p v : ℝ) : ℝ :=
  p*(log p-log v)+(1-p)*(log (1-p)-log (1-v))

noncomputable def K₁ (A B p v : ℝ) : ℝ :=
  A*(log p-log v)-A*(log (1-p)-log (1-v))+B*((1-p)/(1-v)-p/v)

noncomputable def K₂ (A B p v : ℝ) : ℝ :=
  (A*v-p*B)^2/(p*v^2)+(-A*(1-v)+(1-p)*B)^2/((1-p)*(1-v)^2)

theorem KL_affine_deriv {p v : ℝ→ℝ} {A B x : ℝ} (P : HasDerivAt p A x) (V : HasDerivAt v B x)
    (hp : p x∈Ioo (0:ℝ) 1) (hv : v x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => KL (p y) (v y)) (K₁ A B (p x) (v x)) x := by
  have hn := hp.1.ne'
  have vn := hv.1.ne'
  have hn' := (sub_pos.mpr hp.2).ne'
  have vn' := (sub_pos.mpr hv.2).ne'
  have Pc := (hasDerivAt_const x (1:ℝ)).sub P
  have Vc := (hasDerivAt_const x (1:ℝ)).sub V
  have R := (P.mul ((P.log hn).sub (V.log vn))).add
    (Pc.mul ((Pc.log hn').sub (Vc.log vn')))
  convert R using 1
  simp only [K₁,zero_sub]
  field_simp [hn,vn,hn',vn']
  <;> ring

theorem K₁_affine_deriv {p v : ℝ→ℝ} {A B x : ℝ} (P : HasDerivAt p A x) (V : HasDerivAt v B x)
    (hp : p x∈Ioo (0:ℝ) 1) (hv : v x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => K₁ A B (p y) (v y)) (K₂ A B (p x) (v x)) x := by
  have hn := hp.1.ne'
  have vn := hv.1.ne'
  have hn' := (sub_pos.mpr hp.2).ne'
  have vn' := (sub_pos.mpr hv.2).ne'
  have Pc := (hasDerivAt_const x (1:ℝ)).sub P
  have Vc := (hasDerivAt_const x (1:ℝ)).sub V
  have R := (((hasDerivAt_const x A).mul ((P.log hn).sub (V.log vn))).sub
    ((hasDerivAt_const x A).mul ((Pc.log hn').sub (Vc.log vn')))).add
    ((hasDerivAt_const x B).mul ((Pc.div Vc vn').sub (P.div V vn)))
  convert R using 1
  simp only [K₂,zero_sub,zero_mul,zero_add]
  field_simp [hn,vn,hn',vn',mul_ne_zero hn (pow_ne_zero 2 vn),
    mul_ne_zero hn' (pow_ne_zero 2 vn')]
  <;> ring

noncomputable def V (a q y : ℝ) : ℝ := a*q+(a+(1-2*a)*q)*y

theorem v_bounds {a q y : ℝ} (ha : a∈Ioc (0:ℝ) (1/2)) (hq : q∈Ioo (0:ℝ) 1)
    (hy : y∈Icc (0:ℝ) 1) : a*q ≤ V a q y ∧ V a q y∈Ioo (0:ℝ) 1 := by
  have b0 : 0≤a+(1-2*a)*q := add_nonneg ha.1.le (mul_nonneg (by linarith [ha.2]) hq.1.le)
  have L : a*q≤V a q y := by unfold V; linarith [mul_nonneg b0 hy.1]
  have U : V a q y≤a+(1-a)*q := by
    unfold V
    nlinarith [mul_le_mul_of_nonneg_left hy.2 b0]
  exact ⟨L,lt_of_lt_of_le (mul_pos ha.1 hq.1) L,U.trans_lt (by
    nlinarith [mul_pos (show 0<1-a by linarith [ha.2]) (sub_pos.mpr hq.2)])⟩

noncomputable def hardC (a q : ℝ) := q^2*(1-a)^4/(1-a*q)^2
noncomputable def sourceKL (a q : ℝ) (y : ℝ) := KL (a*y) (V a q y)

theorem original_count_curvature_point {a q y : ℝ} (ha : a∈Ioc (0:ℝ) (1/2))
    (hq : q∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    hardC a q ≤ K₂ a (a+(1-2*a)*q) (a*y) (V a q y) := by
  obtain ⟨HL,HV⟩ := v_bounds ha hq ⟨hy.1.le,hy.2.le⟩
  have P : 0<a*y := mul_pos ha.1 hy.1
  have P' : 0<1-a*y := sub_pos.mpr (by nlinarith [mul_pos ha.1 (sub_pos.mpr hy.2),ha.2])
  have H1 : 0<1-V a q y := sub_pos.mpr HV.2
  have H2 : 0≤1-a*q := by linarith
  have D : (1-a*y)*(1-V a q y)^2 ≤ (1-a*q)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show 1-a*y≤1 by linarith) (sq_nonneg _))
    rw [one_mul]
    exact pow_le_pow_left₀ H1.le (sub_le_sub_left HL 1) _
  have N : -a*(1-V a q y)+(1-a*y)*(a+(1-2*a)*q) = q*(1-a)^2 := by unfold V; ring
  unfold K₂ hardC
  rw [N,show (q*(1-a)^2)^2=q^2*(1-a)^4 by ring]
  have NN : 0≤q^2*(1-a)^4 := mul_nonneg (sq_nonneg q) (pow_nonneg (by linarith [ha.2]) 4)
  have R := div_le_div_of_nonneg_left NN
      (mul_pos P' (pow_pos H1 _)) D
  exact R.trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (mul_nonneg P.le (sq_nonneg _))))


private theorem sourceKL_continuous {a q : ℝ} (ha : a∈Ioc (0:ℝ) (1/2))
    (hq : q∈Ioo (0:ℝ) 1) : ContinuousOn (sourceKL a q) (Icc (0:ℝ) 1) := by
  intro y hy
  have P : ContinuousAt (fun z : ℝ => a*z) y := continuousAt_const.mul continuousAt_id
  have Pc : ContinuousAt (fun z : ℝ => 1-a*z) y := continuousAt_const.sub P
  have Q : ContinuousAt (V a q) y := by unfold V; exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have Qc : ContinuousAt (fun z : ℝ => 1-V a q z) y := continuousAt_const.sub Q
  have VH := (v_bounds ha hq hy).2
  have L₁ := Q.log VH.1.ne'
  have L₂ := Qc.log (sub_pos.mpr VH.2).ne'
  have hF : ContinuousAt (fun z => a*z*log (a*z)) y :=
    Real.continuous_mul_log.continuousAt.comp P
  have hG : ContinuousAt (fun z => (1-a*z)*log (1-a*z)) y :=
    Real.continuous_mul_log.continuousAt.comp Pc
  have hh := (hF.sub (P.mul L₁)).add (hG.sub (Pc.mul L₂))
  have EQ : sourceKL a q = (fun z => a*z*log (a*z)-a*z*log (V a q z)+
      ((1-a*z)*log (1-a*z)-(1-a*z)*log (1-V a q z))) := by
    funext z; unfold sourceKL KL; ring
  rw [EQ]
  exact hh.continuousWithinAt

private theorem source_derivs (a q : ℝ) (ha : a∈Ioc (0:ℝ) (1/2)) (hq : q∈Ioo (0:ℝ) 1)
    (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (sourceKL a q) (K₁ a (a+(1-2*a)*q) (a*x) (V a q x)) x ∧
    HasDerivAt (fun y => K₁ a (a+(1-2*a)*q) (a*y) (V a q y))
      (K₂ a (a+(1-2*a)*q) (a*x) (V a q x)) x := by
  have P : HasDerivAt (fun y => a*y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have Q : HasDerivAt (V a q) (a+(1-2*a)*q) x := by
    convert (hasDerivAt_const x (a*q)).add ((hasDerivAt_id x).const_mul (a+(1-2*a)*q)) using 1 <;> simp [V]
  have pI : a*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos ha.1 hx.1,by nlinarith [mul_pos ha.1 (sub_pos.mpr hx.2),ha.2]⟩
  have qI := (v_bounds ha hq ⟨hx.1.le,hx.2.le⟩).2
  exact ⟨KL_affine_deriv P Q pI qI,K₁_affine_deriv P Q pI qI⟩

open scoped Topology
open Filter

/-- Strong convexity with the exact B.5 count curvature, including the
one-sided Bernoulli endpoints of the true count kernel. -/
theorem original_arity_count_chord (a q y : ℝ) (ha : a∈Ioc (0:ℝ) (1/2))
    (hq : q∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    sourceKL a q y ≤ (1-y)*sourceKL a q 0+y*sourceKL a q 1-hardC a q/2*y*(1-y) := by
  let C := hardC a q
  let f : ℝ→ℝ := fun z => sourceKL a q z-C/2*z^2
  let F : ℝ→ℝ := fun z => K₁ a (a+(1-2*a)*q) (a*z) (V a q z)-C*z
  have F₁ (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : HasDerivAt f (F z) z := by
    have Q := ((hasDerivAt_id z).pow 2).const_mul (C/2)
    convert (source_derivs a q ha hq z hz).1.sub Q using 1
    simp [F]
    ring
  have F₂ (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
      HasDerivAt (deriv f) (K₂ a (a+(1-2*a)*q) (a*z) (V a q z)-C) z := by
    have W := (source_derivs a q ha hq z hz).2.sub ((hasDerivAt_id z).const_mul C)
    have W' : HasDerivAt F (K₂ a (a+(1-2*a)*q) (a*z) (V a q z)-C) z := by
      simpa [F] using W
    apply W'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with a ha
    exact (F₁ a ha).deriv
  have FC : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact (sourceKL_continuous ha hq).sub (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · rw [interior_Icc]
      exact fun z hz => (F₁ z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun z hz => (F₂ z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      rw [show deriv^[2] f z=deriv (deriv f) z from rfl,(F₂ z hz).deriv]
      exact sub_nonneg.mpr (original_count_curvature_point ha hq hz)
  have E := FC.2 (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) (sub_nonneg.mpr hy.2) hy.1 (show 1-y+y=1 by ring)
  simp [smul_eq_mul,f] at E
  linarith [show C/2*y^2-y*(C/2)= -(C/2*y*(1-y)) by ring]


noncomputable def srcDen (q : ℝ) := -log (1-q)+log (1-q^2)/q
noncomputable def mixedTangent (q y : ℝ) : ℝ :=
  (0.03*sourceKL (1/4) q y+0.97*sourceKL (1/8) q y)/srcDen q
noncomputable def mixedC (q : ℝ) : ℝ :=
  (0.03*hardC (1/4) q+0.97*hardC (1/8) q)/srcDen q

theorem srcDen_pos (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) : 0<srcDen q :=
  (div_pos (sq_pos_of_ne_zero hq.1.ne') (by norm_num : (0:ℝ)<6)).trans_le
    (FranklV22YZEarlyTangent.original_tangent_denominator q hq)

theorem mixedC_nonneg (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) : 0≤mixedC q := by
  unfold mixedC
  apply div_nonneg _ (srcDen_pos q hq).le
  unfold hardC
  positivity

theorem mixedTangent_chord (q y : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    mixedTangent q y ≤ (1-y)*mixedTangent q 0+y*mixedTangent q 1-mixedC q/2*y*(1-y) := by
  have A := original_arity_count_chord (1/4) q y (by norm_num) hq hy
  have B := original_arity_count_chord (1/8) q y (by norm_num) hq hy
  have Z := add_le_add (mul_le_mul_of_nonneg_left A (by norm_num : (0:ℝ)≤0.03))
    (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤0.97))
  have R := div_le_div_of_nonneg_right Z (srcDen_pos q hq).le
  unfold mixedTangent mixedC
  exact R.trans_eq (by ring)

open scoped BigOperators

/-- Actual .03/.97 endpoint averages with exactly the variance discount that
appears in the original B.5 early transport. -/
theorem original_mixed_count_variance {ι : Type*} [Fintype ι]
    (q m : ℝ) (w p : ι→ℝ) (hq : q∈Ioo (0:ℝ) 1)
    (hp : ∀ i,p i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*p i=m)
    (hM : m∈Ioo (0:ℝ) 1)
    (hfit : (∑ i,w i*FranklV10MaskedConstants.bitEntropy (p i))=
       m*FranklV10MaskedConstants.bitEntropy q/q) :
    2*(∑ i,w i*mixedTangent q (p i)) ≤
      2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))-
      mixedC q*max 0 (m*(1-m)-
        (FranklV10MaskedConstants.bitEntropy m-m*FranklV10MaskedConstants.bitEntropy q/q)/2) := by
  have E := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (mixedTangent_chord q (p i) hq (hp i)) (hw i)
  have R (i : ι) : w i*((1-p i)*mixedTangent q 0+p i*mixedTangent q 1-
      mixedC q/2*p i*(1-p i)) =
        mixedTangent q 0*w i+(mixedTangent q 1-mixedTangent q 0)*(w i*p i)-
        (mixedC q/2)*(w i*(p i*(1-p i))) := by ring
  simp_rw [R,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hw1,hm,mul_one] at E
  have v := FranklV22YZEarlyMoment.fitted_conditional_variance w p m hw hw1 hm hM hp
  rw [hfit] at v
  have v0 : 0≤∑ i,w i*(p i*(1-p i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2))
  have Q := mul_le_mul_of_nonneg_left (max_le v0 v) (mixedC_nonneg q hq)
  linarith only [E,Q,show mixedC q/2*(∑ i,w i*(p i*(1-p i))) =
       (mixedC q*(∑ i,w i*(p i*(1-p i))))/2 by ring]

end FranklV22YZEarlyCountCurvature
#print axioms FranklV22YZEarlyCountCurvature.original_mixed_count_variance
#print axioms FranklV22YZEarlyCountCurvature.original_arity_count_chord
#print axioms FranklV22YZEarlyCountCurvature.original_count_curvature_point
#print axioms FranklV22YZEarlyCountCurvature.K₁_affine_deriv
