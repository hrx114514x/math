import Suite.PPTProductZerosPositiveQuadraticMinor

namespace LeanSuite.PPTSlot
open Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 3000000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "F" => (Sym2 B→E)

/-- One specified analytic determinant already nonzero at the true base
survives to positive physical h. No assertion about zero base minors. -/
theorem seed_actual_positive_linear_and_nonzero_base_analytic
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (a : Fin 3↪B) (ε : ℝ) (εp : 0<ε)
    (f : F→ℂ)
    (fa : AnalyticAt ℂ f (fun Q=>seedHzeroLabeledLift d (a 0) Q (d (a 0):ℂ)))
    (fn : f (fun Q=>seedHzeroLabeledLift d (a 0) Q (d (a 0):ℂ)) ≠ 0) :
    ∃ s : B→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram d (growingSeedQ d s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : F,
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        f Z ≠ 0 ∧ (∀ q : Fin 3↪Sym2 B, seedFamilyAliceDet q Z≠0) := by
  classical
  let D : B→ℂ := fun k=>d k
  let i₀ := a 0
  have good : (d i₀:ℂ)∉seedHzeroBadSet d i₀ := by
    rintro ⟨k,hk,e⟩
    change -((d i₀:ℂ)+d k)=(d i₀:ℂ) at e
    have H : -(d i₀+d k)=d i₀ := by exact_mod_cast e
    linarith [dp i₀,dp k]
  let Y (Q : Sym2 B) := seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)
  have ex (Q : Sym2 B) :
      ∃ G : P→E,AnalyticAt ℂ G (seedBaseRates d) ∧ G (seedBaseRates d)=Y Q ∧
        (∀ᶠ x in 𝓝 (seedBaseRates d),seedFullParameterChart D (seedSymInf Q) (x.1,G x)=(x.2,0,0,0)) ∧
        (∀ᶠ r in 𝓝 (D,Y Q),seedFullParameterChart D (seedSymInf Q) r=(r.2.1,0,0,0)→G (r.1,r.2.1)=r.2) := by
    simpa only [seed_hzero_base_update_identity,seedBaseRates,Y,D] using
      seed_hzero_labeled_full_holomorphic_lift d dp dh i₀ Q (d i₀:ℂ) good
  choose G ga g0 gr gl using ex
  let K (x : P) : F := fun k=>G k x
  have KG : seedHFamilyGerm D seedSymInf (seedBaseRates d) Y K :=
    ⟨analyticAt_pi_iff.mpr ga,funext g0,gr⟩
  have dr : star D=D := by funext k; simp [D,Pi.star_apply]
  have re (Q : Sym2 B) : ∀ᶠ x : P in 𝓝 (seedBaseRates d), star x=x → star (G Q x)=G Q x := by
    have h0 : (Y Q).1=0 := (seed_hzero_labeled_lift_regular d dp i₀ Q (d i₀:ℂ) good).2.1
    change ∀ᶠ x : P in 𝓝 (D,(0:ℂ)), star x=x → star (G Q x)=G Q x
    rw [←h0]
    apply seed_regular_real_parameter_lift D D dr (seedSymInf Q) (Y Q) (seed_hzero_base_star d i₀ Q) (G Q)
    · rw [h0]; exact ga Q
    · rw [h0]; exact g0 Q
    · rw [h0]; exact gr Q
    · exact gl Q
  obtain ⟨AA,_⟩ := seed_all_full_spark_determinants_nonzero_germs d dp dh i₀ K KG a
  let J := Option (Fin 3↪Sym2 B)
  let T : J → F→ℂ := fun j=>Option.elim j f (fun q=>seedFamilyAliceDet q)
  have KA : AnalyticAt ℂ K (seedBaseRates d) := KG.1
  have KG0 : K (seedBaseRates d) = Y := funext g0
  have TA (j : J) : AnalyticAt ℂ (T j∘K) (seedBaseRates d) := by
    cases j with
    | none =>
      apply AnalyticAt.comp ?_ KA
      rw [KG0]
      exact fa
    | some q => exact (seed_family_alice_det_analytic q (K (seedBaseRates d))).comp KA
  have TN (j : J) : ¬(T j∘K) =ᶠ[𝓝 (seedBaseRates d)] 0 := by
    cases j with
    | none =>
      intro e
      have ee : f (K (seedBaseRates d)) = 0 := e.self_of_nhds
      rw [KG0] at ee
      exact fn ee
    | some q => exact AA q
  let ok (x : P) := (x.2.re<ε) ∧
    ∀ Q, seedFullParameterChart D (seedSymInf Q) (x.1,K x Q)=(x.2,0,0,0) ∧
      (star x=x → star (K x Q)=K x Q)
  have evC : ∀ᶠ x : P in 𝓝 (seedBaseRates d),x.2.re<ε := by
    apply ContinuousAt.eventually_lt (g:=fun _=>ε)
      (Complex.continuous_re.comp continuous_snd).continuousAt continuousAt_const
    simpa [seedBaseRates] using εp
  have ev : ∀ᶠ x in 𝓝 (seedBaseRates d),ok x :=
    evC.and (eventually_all.mpr (fun Q=>(gr Q).and (re Q)))
  obtain ⟨s,h,hp,H,det⟩ := seed_positive_parameter_point_avoids_finitely_many_germs
    d (fun j=>T j∘K) TA TN ok ev
  let X := growingSeedGram d (growingSeedQ d s h) h s
  let q : P := (fun k=>(s k:ℂ),(h:ℂ))
  have sr : star q=q := by
    refine Prod.ext ?_ (Complex.conj_ofReal h)
    funext k
    exact Complex.conj_ofReal (s k)
  have ⟨ps,L,R⟩ := actual_growing_seed_both_PT d s h hp.le dh
  have hε : h<ε := by simpa only [Complex.ofReal_re] using H.1
  refine ⟨s,h,hp,hε,ps,L,R,K q,?_,det none,fun l=>det (some l)⟩
  intro k
  have ep := (H.2 k).1
  exact ⟨(H.2 k).2 sr,seed_full_chart_actual_gram_kernel d s h (seedSymInf k) (K q k) ep⟩

/-- The original first quadratic case: a true positive-h PPT pencil and
the six lifted original nodes with nonzero quadratic Veronese minor. -/
theorem original_pencil_three_common_linear_quadratic (ε : ℝ) (εp : 0<ε) :
    letI : DecidableEq (Fin 3) := (inferInstance : LinearOrder (Fin 3)).toDecidableEq
    ∃ s : Fin 3→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram quadraticPencilRate (growingSeedQ quadraticPencilRate s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : QuadraticSeedFamily (Fin 3),
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        pencilQuadraticDet Z ≠ 0 ∧
          (∀ q : Fin 3↪Sym2 (Fin 3), seedFamilyAliceDet q Z≠0) := by
  letI : DecidableEq (Fin 3) := (inferInstance : LinearOrder (Fin 3)).toDecidableEq
  have dp (i : Fin 3) : 0 < quadraticPencilRate i := by
    fin_cases i <;> norm_num [quadraticPencilRate]
  have dh : Function.Injective quadraticPencilRate := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [quadraticPencilRate] at e ⊢
  exact seed_actual_positive_linear_and_nonzero_base_analytic quadraticPencilRate dp dh (Function.Embedding.refl _) ε εp
    pencilQuadraticDet (pencil_quadratic_det_analytic _) pencil_quadratic_actual_base_det

#print axioms seed_actual_positive_linear_and_nonzero_base_analytic
#print axioms original_pencil_three_common_linear_quadratic
end
end LeanSuite.PPTSlot
