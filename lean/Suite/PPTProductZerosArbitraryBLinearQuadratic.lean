import Suite.PPTProductZerosMonomialTransport
import Suite.PPTProductZerosQuadraticEmbedded

namespace LeanSuite.PPTSlot
open Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 3000000
variable {B I : Type} [Fintype B] [LinearOrder B] [Fintype I] [DecidableEq I]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "F" => (Sym2 B→E)

/-- One specified analytic determinant already nonzero at the true base
survives to positive physical h. No assertion about zero base minors. -/
theorem seed_actual_positive_linear_and_monomial_all
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (a : Fin 3↪B) (ε : ℝ) (εp : 0<ε)
    (ex : I → ℕ × ℕ) (q₀ : I↪Sym2 B)
    (fn : seedFamilyMonomialDet ex q₀ (fun Q=>seedHzeroLabeledLift d (a 0) Q (d (a 0):ℂ)) ≠ 0) :
    ∃ s : B→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram d (growingSeedQ d s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : F,
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        (∀ q : I↪Sym2 B, seedFamilyMonomialDet ex q Z≠0) ∧
          (∀ q : Fin 3↪Sym2 B, seedFamilyAliceDet q Z≠0) := by
  classical
  let D : B→ℂ := fun k=>d k
  let i₀ := a 0
  have good : (d i₀:ℂ)∉seedHzeroBadSet d i₀ := by
    rintro ⟨k,hk,e⟩
    change -((d i₀:ℂ)+d k)=(d i₀:ℂ) at e
    have H : -(d i₀+d k)=d i₀ := by exact_mod_cast e
    linarith [dp i₀,dp k]
  let Y (Q : Sym2 B) := seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)
  have panels (Q : Sym2 B) :
      ∃ G : P→E,AnalyticAt ℂ G (seedBaseRates d) ∧ G (seedBaseRates d)=Y Q ∧
        (∀ᶠ x in 𝓝 (seedBaseRates d),seedFullParameterChart D (seedSymInf Q) (x.1,G x)=(x.2,0,0,0)) ∧
        (∀ᶠ r in 𝓝 (D,Y Q),seedFullParameterChart D (seedSymInf Q) r=(r.2.1,0,0,0)→G (r.1,r.2.1)=r.2) := by
    simpa only [seed_hzero_base_update_identity,seedBaseRates,Y,D] using
      seed_hzero_labeled_full_holomorphic_lift d dp dh i₀ Q (d i₀:ℂ) good
  choose G ga g0 gr gl using panels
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
  have MM := seed_all_monomial_minors_nonzero_germs d dp dh i₀ K KG ex q₀ fn
  let J := (Fin 3↪Sym2 B) ⊕ (I↪Sym2 B)
  let T : J→F→ℂ := Sum.elim (fun q=>seedFamilyAliceDet q) (fun q=>seedFamilyMonomialDet ex q)
  have KA : AnalyticAt ℂ K (seedBaseRates d) := KG.1
  have TA (j : J) : AnalyticAt ℂ (T j∘K) (seedBaseRates d) := by
    cases j with
    | inl q => exact (seed_family_alice_det_analytic q (K (seedBaseRates d))).comp KA
    | inr q => exact (seed_monomial_det_analytic ex q (K (seedBaseRates d))).comp KA
  have TN (j : J) : ¬(T j∘K) =ᶠ[𝓝 (seedBaseRates d)] 0 := by
    cases j with
    | inl q => exact AA q
    | inr q => exact MM q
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
  refine ⟨s,h,hp,hε,ps,L,R,K q,?_,(fun q=>det (Sum.inr q)),fun q=>det (Sum.inl q)⟩
  intro k
  have ep := (H.2 k).1
  exact ⟨(H.2 k).2 sr,seed_full_chart_actual_gram_kernel d s h (seedSymInf k) (K q k) ep⟩

/-- For every b≥3 the canonical power-of-two real pencil has
simultaneously every linear triple and every six-node quadratic minor
nonzero at one genuine positive-h parameter. -/
theorem product_zeros_arbitrary_b_linear_quadratic (b : ℕ) (bh : 3≤b) (ε : ℝ) (εp : 0<ε) :
    letI : DecidableEq (Fin b) := (inferInstance : LinearOrder (Fin b)).toDecidableEq
    let d : Fin b→ℝ := fun i => (2:ℝ)^i.val
    ∃ s : Fin b→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram d (growingSeedQ d s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : QuadraticSeedFamily (Fin b),
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        (∀ q : Fin 6↪Sym2 (Fin b), seedFamilyMonomialDet pencilQuadraticExponents q Z≠0) ∧
        (∀ q : Fin 3↪Sym2 (Fin b), seedFamilyAliceDet q Z≠0) := by
  letI : DecidableEq (Fin b) := (inferInstance : LinearOrder (Fin b)).toDecidableEq
  let d : Fin b→ℝ := fun i => (2:ℝ)^i.val
  let a : Fin 3↪o Fin b := Fin.castLEOrderEmb bh
  have dp (i : Fin b) : 0 < d i := pow_pos (by norm_num) _
  have dh : Function.Injective d := by
    intro i j e
    apply Fin.ext
    exact pow_right_injective₀ (by norm_num : 0<(2:ℝ)) (by norm_num : (2:ℝ)≠1) e
  have ag (i : Fin 3) : d (a i)=quadraticPencilRate i := by
    fin_cases i
    · change (2:ℝ)^0=1
      norm_num
    · change (2:ℝ)^1=2
      norm_num
    · change (2:ℝ)^2=4
      norm_num
  exact seed_actual_positive_linear_and_monomial_all d dp dh a.toEmbedding ε εp
    pencilQuadraticExponents (pencilQuadraticEmbeddedLabels a)
    (pencil_quadratic_embedded_base_minor d (a 0) a ag)

#print axioms seed_actual_positive_linear_and_monomial_all
#print axioms product_zeros_arbitrary_b_linear_quadratic
end
end LeanSuite.PPTSlot
