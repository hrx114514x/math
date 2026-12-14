import Suite.PPTProductZerosOrientationFactor

namespace LeanSuite.PPTSlot
open Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
local instance : DecidableEq (Fin 3) := (inferInstance : LinearOrder (Fin 3)).toDecidableEq
set_option maxHeartbeats 2200000
local notation "E" => QuadraticSeedLift (Fin 3)
local notation "F" => QuadraticSeedFamily (Fin 3)
local notation "D" => (fun k : Fin 3 => (quadraticPencilRate k:ℂ))
local notation "P" => ((Fin 3→ℂ) × ℂ)

theorem seed_triple_orientation_slope_analytic (Z : F) :
    AnalyticAt ℂ seedTripleOrientationSlope Z := by
  let p (i : Fin 3) : F→L[ℂ]E := ContinuousLinearMap.proj (orientationPencilLabel i)
  let T (i : Fin 3) : F→L[ℂ]ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp (p i)))
  let y (i k : Fin 3) : F→L[ℂ]ℂ :=
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp (p i))))
  let U (i : Fin 3) : F→L[ℂ]ℂ := y i 1+y i 2
  exact (((U 1).analyticAt Z |>.sub ((U 0).analyticAt Z)).mul
      ((T 2).analyticAt Z |>.sub ((T 0).analyticAt Z))).sub
    (((U 2).analyticAt Z |>.sub ((U 0).analyticAt Z)).mul
      ((T 1).analyticAt Z |>.sub ((T 0).analyticAt Z)))

private theorem orientation_sym_inf (i : Fin 3) : seedSymInf (orientationPencilLabel i)=0 := by
  change min 0 i=0
  simp

/-- The previously collinear triple (00,01,02) has a simple zero of its
orientation determinant on the actual analytic h-lift of the original
pencil, with s fixed at the original starting rates (1,2,4). -/
theorem original_pencil_collinear_triple_transverse :
    ∃ Z : ℂ→F, Z 0=seedTripleBase ∧ AnalyticAt ℂ Z 0 ∧
      seedFamilyAliceDet orientationPencilLabel (Z 0)=0 ∧
      HasDerivAt (fun h=>seedFamilyAliceDet orientationPencilLabel (Z h)) ((32/15:ℂ)) 0 ∧
      (∀ᶠ h : ℂ in 𝓝 0,
        (∀ Q, seedFullParameterChart D (seedSymInf Q) (D,Z h Q)=(h,0,0,0)) ∧
        (star h=h → ∀ Q, star (Z h Q)=Z h Q) ∧
        (h≠0 → seedFamilyAliceDet orientationPencilLabel (Z h)≠0)) := by
  classical
  have dp (i : Fin 3) : 0 < quadraticPencilRate i := by
    fin_cases i <;> norm_num [quadraticPencilRate]
  have dh : Function.Injective quadraticPencilRate := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [quadraticPencilRate] at e ⊢
  let d := quadraticPencilRate
  have good : (d 0:ℂ)∉seedHzeroBadSet d 0 := by
    rintro ⟨k,_,e⟩
    change -((d 0:ℂ)+d k)=(d 0:ℂ) at e
    have H : -(d 0+d k)=d 0 := by exact_mod_cast e
    linarith [dp 0,dp k]
  have ex (Q : Sym2 (Fin 3)) :
      ∃ G : P→E,AnalyticAt ℂ G (D,0) ∧ G (D,0)=seedTripleBase Q ∧
        (∀ᶠ x in 𝓝 ((D,0):P),seedFullParameterChart D (seedSymInf Q) (x.1,G x)=(x.2,0,0,0)) ∧
        (∀ᶠ r in 𝓝 (D,seedTripleBase Q),seedFullParameterChart D (seedSymInf Q) r=(r.2.1,0,0,0)→G (r.1,r.2.1)=r.2) := by
    simpa only [seed_hzero_base_update_identity,seedTripleBase,d] using
      seed_hzero_labeled_full_holomorphic_lift d dp dh 0 Q (d 0:ℂ) good
  choose G ga gz gr gl using ex
  let e (h : ℂ) : P := (D,h)
  have ea : AnalyticAt ℂ e 0 := analyticAt_const.prod analyticAt_id
  let Z (h : ℂ) : F := fun Q => G Q (e h)
  have Z0 : Z 0=seedTripleBase := funext gz
  have za : AnalyticAt ℂ Z 0 := analyticAt_pi_iff.mpr fun Q=>(ga Q).comp ea
  have charts : ∀ᶠ h : ℂ in 𝓝 0,
      ∀ Q,seedFullParameterChart D (seedSymInf Q) (D,Z h Q)=(h,0,0,0) := by
    exact ea.continuousAt.eventually (eventually_all.mpr gr)
  have dr : star D=D := by funext k; simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal]
  have realf (Q : Sym2 (Fin 3)) : ∀ᶠ x : P in 𝓝 (D,0), star x=x → star (G Q x)=G Q x := by
    have h0 : (seedTripleBase Q).1=0 :=
      (seed_hzero_labeled_lift_regular d dp 0 Q (d 0:ℂ) good).2.1
    rw [←h0]
    apply seed_regular_real_parameter_lift D D dr (seedSymInf Q) (seedTripleBase Q)
      (seed_hzero_base_star d 0 Q) (G Q)
    · rw [h0]; exact ga Q
    · rw [h0]; exact gz Q
    · rw [h0]; exact gr Q
    · exact gl Q
  have realz : ∀ᶠ h : ℂ in 𝓝 0, star h=h → ∀ Q,star (Z h Q)=Z h Q := by
    filter_upwards [ea.continuousAt.eventually (eventually_all.mpr realf)] with h hh hr Q
    exact hh Q (Prod.ext dr hr)
  have eq : (fun h=>seedFamilyAliceDet orientationPencilLabel (Z h)) =ᶠ[𝓝 0]
      (fun h=>h*seedTripleOrientationSlope (Z h)) := by
    filter_upwards [charts] with h hc
    rw [←seed_triple_orientation_is_original_det]
    apply seed_triple_orientation_exact_factor
    intro i
    simpa only [orientation_sym_inf] using hc (orientationPencilLabel i)
  have qa := (seed_triple_orientation_slope_analytic (Z 0)).comp za
  have q0 : seedTripleOrientationSlope (Z 0) = (32/15:ℂ) := by
    rw [Z0,seed_triple_orientation_exact_initial_slope]
  have deriv := (hasDerivAt_id' (x:=(0:ℂ))).mul qa.differentiableAt.hasDerivAt
  have deriv' : HasDerivAt (fun h=>h*seedTripleOrientationSlope (Z h)) ((32/15:ℂ)) 0 := by
    simpa only [one_mul,zero_mul,add_zero,q0,Function.comp_apply] using deriv
  have qnon : ∀ᶠ h in 𝓝 (0:ℂ), seedTripleOrientationSlope (Z h)≠0 := by
    have c : ContinuousAt (fun h=>seedTripleOrientationSlope (Z h)) 0 := qa.continuousAt
    exact c.eventually_ne (by rw [q0]; norm_num)
  refine ⟨Z,Z0,za,?_,deriv'.congr_of_eventuallyEq eq,?_⟩
  · have ee := eq.self_of_nhds
    simpa only [zero_mul] using ee
  · filter_upwards [charts,realz,eq,qnon] with h ch rh eh qh
    exact ⟨ch,rh,fun hn=>by rw [eh]; exact mul_ne_zero hn qh⟩

/-- No variation of s is needed for this particular triple: all sufficiently
small positive real h have genuine PPT Gram kernels and nonzero orientation. -/
theorem original_pencil_collinear_triple_actual_positive :
    ∃ ε : ℝ, 0<ε ∧ ∃ Z : ℂ→F, ∀ h : ℝ, 0<h → h<ε →
      let X := growingSeedGram quadraticPencilRate
        (growingSeedQ quadraticPencilRate quadraticPencilRate h) h quadraticPencilRate
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      (∀ Q,star (Z (h:ℂ) Q)=Z (h:ℂ) Q ∧ (Z (h:ℂ) Q).2.2.2≠0 ∧
        X*ᵥprodVec (growingSeedChart (Z (h:ℂ) Q).2.1 (Z (h:ℂ) Q).2.2.1)
          (Z (h:ℂ) Q).2.2.2=0) ∧
      seedFamilyAliceDet orientationPencilLabel (Z (h:ℂ))≠0 := by
  obtain ⟨Z,_,_,_,_,ev⟩ := original_pencil_collinear_triple_transverse
  obtain ⟨ε,ep,eg⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε,ep,Z,?_⟩
  intro h hp he
  have nd : dist (h:ℂ) 0<ε := by simpa [dist_zero_right,Complex.norm_real,abs_of_pos hp] using he
  obtain ⟨chart,re,det⟩ := eg nd
  have dh : Function.Injective quadraticPencilRate := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [quadraticPencilRate] at e ⊢
  obtain ⟨ps,pl,pr⟩ := actual_growing_seed_both_PT quadraticPencilRate quadraticPencilRate h hp.le dh
  have h0 : (h:ℂ)≠0 := by exact_mod_cast (ne_of_gt hp)
  refine ⟨ps,pl,pr,?_,det h0⟩
  intro Q
  exact ⟨re (Complex.conj_ofReal h) Q,
    seed_full_chart_actual_gram_kernel quadraticPencilRate quadraticPencilRate h
      (seedSymInf Q) (Z (h:ℂ) Q) (chart Q)⟩

#print axioms original_pencil_collinear_triple_transverse
#print axioms original_pencil_collinear_triple_actual_positive
end
end LeanSuite.PPTSlot
