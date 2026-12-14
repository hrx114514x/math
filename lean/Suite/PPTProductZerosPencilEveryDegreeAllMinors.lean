import Suite.PPTProductZerosGeneralDegreeEmbeddedMinor

namespace LeanSuite.PPTSlot
open Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 3000000
variable (b : ℕ)
local notation "E" => ℂ × ℂ × ℂ × (Fin b→ℂ)
local notation "P" => (Fin b→ℂ) × ℂ
local notation "F" => (Sym2 (Fin b)→E)

/-- Original simultaneous degree-minor assertion: every degree n<b
and every permitted selection of binomial(n+2,2) distinct labelled
nodes. All use one actual positive real pencil parameter. The monomial
rows are indexed by Sym2(Fin(n+1)), in the chart (a,t,1). -/
theorem product_zeros_pencil_every_degree_all_minors
    (bh : 3≤b) (ε : ℝ) (εp : 0<ε) :
    letI : DecidableEq (Fin b) := (inferInstance : LinearOrder (Fin b)).toDecidableEq
    let d : Fin b→ℝ := fun i => (2:ℝ)^i.val
    ∃ s : Fin b→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram d (growingSeedQ d s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : F,
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        ∀ n : Fin b, ∀ q : Sym2 (Fin (n.val+1))↪Sym2 (Fin b),
          seedFamilyMonomialDet (pencilTriangleExponents n.val) q Z≠0 := by
  letI : DecidableEq (Fin b) := (inferInstance : LinearOrder (Fin b)).toDecidableEq
  let d : Fin b→ℝ := fun i => (2:ℝ)^i.val
  have dp (i : Fin b) : 0 < d i := pow_pos (by norm_num) _
  have dh : Function.Injective d := by
    intro i j e
    apply Fin.ext
    exact pow_right_injective₀ (by norm_num : 0<(2:ℝ)) (by norm_num : (2:ℝ)≠1) e
  letI : NeZero b := ⟨by omega⟩
  classical
  let D : (Fin b)→ℂ := fun k=>d k
  let i₀ : Fin b := 0
  have good : (d i₀:ℂ)∉seedHzeroBadSet d i₀ := by
    rintro ⟨k,hk,e⟩
    change -((d i₀:ℂ)+d k)=(d i₀:ℂ) at e
    have H : -(d i₀+d k)=d i₀ := by exact_mod_cast e
    linarith [dp i₀,dp k]
  let Y (Q : Sym2 (Fin b)) := seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)
  have panels (Q : Sym2 (Fin b)) :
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
  have re (Q : Sym2 (Fin b)) : ∀ᶠ x : P in 𝓝 (seedBaseRates d), star x=x → star (G Q x)=G Q x := by
    have h0 : (Y Q).1=0 := (seed_hzero_labeled_lift_regular d dp i₀ Q (d i₀:ℂ) good).2.1
    change ∀ᶠ x : P in 𝓝 (D,(0:ℂ)), star x=x → star (G Q x)=G Q x
    rw [←h0]
    apply seed_regular_real_parameter_lift D D dr (seedSymInf Q) (Y Q) (seed_hzero_base_star d i₀ Q) (G Q)
    · rw [h0]; exact ga Q
    · rw [h0]; exact g0 Q
    · rw [h0]; exact gr Q
    · exact gl Q

  let J := Σ n : Fin b, (Sym2 (Fin (n.val+1))↪Sym2 (Fin b))
  let T (j : J) : F→ℂ := seedFamilyMonomialDet (pencilTriangleExponents j.1.val) j.2
  have KA : AnalyticAt ℂ K (seedBaseRates d) := KG.1
  have TA (j : J) : AnalyticAt ℂ (T j∘K) (seedBaseRates d) :=
    (seed_monomial_det_analytic _ _ _).comp KA
  have TN (j : J) : ¬(T j∘K) =ᶠ[𝓝 (seedBaseRates d)] 0 := by
    let a : Fin (j.1.val+1)↪o Fin b := Fin.castLEOrderEmb (Nat.succ_le_iff.mpr j.1.isLt)
    exact seed_all_monomial_minors_nonzero_germs d dp dh i₀ K KG
      (pencilTriangleExponents j.1.val) (pencilTriangleEmbeddedLabels a)
      (pencil_general_degree_embedded_base_minor a d dp dh i₀) j.2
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
  refine ⟨s,h,hp,hε,ps,L,R,K q,?_,fun n l=>det ⟨n,l⟩⟩
  intro k
  have ep := (H.2 k).1
  exact ⟨(H.2 k).2 sr,seed_full_chart_actual_gram_kernel d s h (seedSymInf k) (K q k) ep⟩


#print axioms product_zeros_pencil_every_degree_all_minors
end
end LeanSuite.PPTSlot
