import Suite.PPTV24GrowingSeedAllNonzeroGerms
import Suite.PPTV24GrowingSeedPositiveParameterPoint
import Suite.PPTV24GrowingSeedRegularConjugation
import Suite.PPTV24GrowingSeedChartTrueKernel
import Suite.PPTV23GrowingSeedFormula
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology BigOperators Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "F" => (Sym2 B→E)

theorem seed_hzero_base_star (d : B→ℝ) (i : B) (Q : Sym2 B) :
    star (seedHzeroLabeledLift d i Q (d i:ℂ))=seedHzeroLabeledLift d i Q (d i:ℂ) := by
  simp only [seedHzeroLabeledLift,seed_hzero_base_update_identity]
  split_ifs <;> simp only [Prod.star_def,star_zero,star_sub,star_add,star_neg,star_mul',star_pow,star_div₀,
    Complex.star_def,Complex.conj_ofReal]
  all_goals
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext k
    simp only [Pi.star_apply,Pi.add_apply,Pi.single_apply,star_add,star_neg,star_sub,star_div₀,
      Complex.star_def,Complex.conj_ofReal]
    split_ifs <;> simp

theorem seed_source_growing_real_full_spark
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (a : Fin 3↪B) :
    ∃ s : B→ℝ,∃ h : ℝ,0<h ∧
      let X := growingSeedGram d (growingSeedQ d s h) h s
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : F,
        (∀ Q,star (Z Q)=Z Q ∧ (Z Q).2.2.2≠0 ∧ X*ᵥprodVec (growingSeedChart (Z Q).2.1 (Z Q).2.2.1) (Z Q).2.2.2=0) ∧
        (∀ q : Fin 3↪Sym2 B, seedFamilyAliceDet q Z≠0) ∧
        (∀ q : B↪Sym2 B, seedFamilyBobDet q Z≠0) := by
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
    apply seed_regular_real_parameter_lift D D dr _ (Y Q) (seed_hzero_base_star d i₀ Q) (G Q)
    · rw [h0]; exact ga Q
    · rw [h0]; exact g0 Q
    · rw [h0]; exact gr Q
    · exact gl Q
  obtain ⟨AA,BB⟩ := seed_all_full_spark_determinants_nonzero_germs d dp dh i₀ K KG a
  let J := (Fin 3↪Sym2 B) ⊕ (B↪Sym2 B)
  let T : J → F→ℂ := Sum.elim (fun q=>seedFamilyAliceDet q) (fun q=>seedFamilyBobDet q)
  have TA (j : J) : AnalyticAt ℂ (T j∘K) (seedBaseRates d) := by
    cases j with
    | inl q => exact (seed_family_alice_det_analytic q (K (seedBaseRates d))).comp KG.1
    | inr q => exact (seed_family_bob_det_analytic q (K (seedBaseRates d))).comp KG.1
  have TN (j : J) : ¬T j∘K =ᶠ[𝓝 (seedBaseRates d)] 0 := by
    cases j with
    | inl q => exact AA q
    | inr q => exact BB q
  let ok (x : P) := ∀ Q, seedFullParameterChart D (seedSymInf Q) (x.1,K x Q)=(x.2,0,0,0) ∧
    (star x=x → star (K x Q)=K x Q)
  have ev : ∀ᶠ x in 𝓝 (seedBaseRates d),ok x := eventually_all.mpr (fun Q=>(gr Q).and (re Q))
  obtain ⟨s,h,hp,H,det⟩ := seed_positive_parameter_point_avoids_finitely_many_germs d (fun j=>T j∘K) TA TN ok ev
  let X := growingSeedGram d (growingSeedQ d s h) h s
  let q : P := (fun k=>(s k:ℂ),(h:ℂ))
  have sr : star q=q := by
    refine Prod.ext ?_ (Complex.conj_ofReal h)
    funext k
    exact Complex.conj_ofReal (s k)
  have ⟨ps,L,R⟩ := actual_growing_seed_both_PT d s h hp.le dh
  refine ⟨s,h,hp,ps,L,R,K q,?_,fun p=>det (Sum.inl p),fun p=>det (Sum.inr p)⟩
  intro k
  have ep := (H k).1
  exact ⟨(H k).2 sr,seed_full_chart_actual_gram_kernel d s h (seedSymInf k) (K q k) ep⟩

#print axioms seed_source_growing_real_full_spark
end
end LeanSuite.PPTSlot
