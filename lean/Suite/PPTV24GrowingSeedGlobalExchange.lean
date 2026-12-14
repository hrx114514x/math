import Suite.PPTV24GrowingSeedActualSplitExchange
import Suite.PPTV24GrowingSeedHzeroGermTransport
import Suite.PPTV24GrowingSeedPivotRegular
import Suite.PPTV24GrowingSeedDeterminantGauge
namespace LeanSuite.PPTSlot
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "F" => (Sym2 B→E)

def seedBaseRates (d : B→ℝ) : P := (fun k=>d k,0)

theorem seed_hzero_base_update_identity (d : B→ℝ) (i : B) :
    seedHzeroMove d i (d i:ℂ)=(fun k=>(d k:ℂ)) := by
  funext k
  by_cases e : k=i
  · subst k; simp [seedHzeroMove]
  · simp [seedHzeroMove,Function.update_of_ne e]

theorem seed_hzero_base_gauge_independent (d : B→ℝ) (i j : B) (Q : Sym2 B) :
    seedHzeroLabeledLift d i Q (d i:ℂ)=seedHzeroLabeledLift d j Q (d j:ℂ) := by
  simp only [seedHzeroLabeledLift,seed_hzero_base_update_identity]

def seedTestGaugeInvariant (T : F→ℂ) : Prop :=
  ∀ (G H : P→F) (a : P) (c : P→Sym2 B→ℂ),
    (∀ᶠ x in 𝓝 a,∀ k,(H x k).2.1=(G x k).2.1 ∧ (H x k).2.2.1=(G x k).2.2.1 ∧
       (H x k).2.2.2=c x k • (G x k).2.2.2) →
    (∀ᶠ x in 𝓝 a,∀ k,c x k≠0) →
    ((T∘H =ᶠ[𝓝 a] 0) ↔ (T∘G =ᶠ[𝓝 a] 0))

theorem seed_alice_test_gauge_invariant (q : Fin 3→Sym2 B) :
    seedTestGaugeInvariant (seedFamilyAliceDet q) := by
  intro G H a c e ne
  exact seed_alice_germ_scaling_invariant q G H a (e.mono (fun _ h k=>⟨(h k).1,(h k).2.1⟩))

theorem seed_bob_test_gauge_invariant (q : B→Sym2 B) :
    seedTestGaugeInvariant (seedFamilyBobDet q) := by
  intro G H a c e ne
  exact seed_bob_germ_scaling_invariant q G H c a (e.mono (fun _ h k=>(h k).2.2)) ne

theorem seed_source_base_analytic_transposition
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d)
    (i j k₀ : B) (ij : i≠j)
    (K : P→F) (KG : seedHFamilyGerm (fun k=>(d k:ℂ)) seedSymInf
      (seedBaseRates d) (fun Q=>seedHzeroLabeledLift d k₀ Q (d k₀:ℂ)) K)
    (T : F→ℂ) (TA : ∀ Y,AnalyticAt ℂ T Y) (TI : seedTestGaugeInvariant T) :
    let σ := Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))
    (T∘K =ᶠ[𝓝 (seedBaseRates d)] 0) ↔
      (T∘(fun x k=>K x (σ k)) =ᶠ[𝓝 (seedBaseRates d)] 0) := by
  dsimp only
  let σ := Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))
  let D : B→ℂ := fun k=>d k
  let aTag := Sym2.mk (i,i)
  let bTag := Sym2.mk (i,j)
  have ab : aTag≠bTag := by
    intro e
    rcases Sym2.mk_eq_mk_iff.mp e with h|h
    · exact ij (congrArg Prod.snd h)
    · exact ij (congrArg Prod.fst h)
  obtain ⟨w,ok,SwapEnd⟩ := seed_source_split_base_analytic_transposition d dp dh i j ij
  let q : P := (seedHzeroMove d i (w:ℂ),0)
  obtain ⟨γ,G,ga,g0,gr,trace⟩ := seed_hzero_labeled_analytic_germ_transport d dp dh i w ok
  let cp (t : unitInterval) : P := (seedHzeroMove d i (γ t),0)
  have c0 : cp 0=seedBaseRates d := by simp [cp,seedBaseRates,seed_hzero_base_update_identity]
  have c1 : cp 1=q := by simp [cp,q]
  let V := G 1
  let R (Y : F) (k : Sym2 B) := if k=bTag then seedPivotRenormalize i (Y k) else Y k
  let J := R∘V
  let Y := seedSplitGauge d i j (w:ℂ)
  have V0 (k : Sym2 B) : V q k=seedHzeroLabeledLift d i k (w:ℂ) := by
    have e := g0 1 k
    change G 1 (cp 1) k=seedHzeroLabeledLift d i k (γ 1) at e
    simpa only [V,c1,Path.target] using e
  have Vq : AnalyticAt ℂ V q := by rw [←c1]; exact ga 1
  have Va (k : Sym2 B) : AnalyticAt ℂ (fun x=>V x k) q := (analyticAt_pi_iff.mp Vq) k
  have Vg (k : Sym2 B) : ∀ᶠ x in 𝓝 q,seedFullParameterChart D (seedSymInf k) (x.1,V x k)=(x.2,0,0,0) := by
    rw [←c1]; exact gr 1 k
  have nz : (V q bTag).2.2.2 i≠0 := by
    rw [V0]; exact (seed_hzero_ij_label_orient_pivot d dp i j ij (w:ℂ) ok).1
  have pp (k : Sym2 B) (e : k≠bTag) : seedSplitPivot i j k=seedSymInf k := by
    by_cases ea : k=aTag
    · subst k
      change seedGlueTwoLabels aTag bTag i i (fun u=>seedSymInf u.1) aTag=_
      rw [seedGlueTwoLabels_left]
      exact (min_self i).symm
    · exact seedGlueTwoLabels_other aTag bTag i i (fun u=>seedSymInf u.1) ⟨k,ea,e⟩
  have pB : seedSplitPivot i j bTag=i := seedGlueTwoLabels_right aTag bTag ab i i _
  have Vc : ContinuousAt (fun x : P=>(V x bTag).2.2.2 i) q :=
    (continuous_apply i).continuousAt.comp (Va bTag).continuousAt.snd.snd.snd
  have nze : ∀ᶠ x : P in 𝓝 q,(V x bTag).2.2.2 i≠0 := Vc.eventually_ne nz
  have JG : seedHFamilyGerm D (seedSplitPivot i j) q Y J := by
    refine ⟨analyticAt_pi_iff.mpr (fun k=>?_),funext (fun k=>?_),fun k=>?_⟩
    · by_cases e : k=bTag
      · subst k
        have a := AnalyticAt.comp (f:=fun x : P=>V x bTag) (g:=seedPivotRenormalize i)
          (seed_pivot_renormalize_analytic i (V q bTag) nz) (Va bTag)
        simpa only [J,R,Function.comp_apply,if_true] using a
      · simpa only [J,R,Function.comp_apply,if_neg e] using Va k
    · simp only [J,R,Y,seedSplitGauge,Function.comp_apply,V0,bTag]
    · by_cases e : k=bTag
      · subst k; rw [pB]
        filter_upwards [Vg bTag,nze] with x r nr
        simpa only [J,R,Function.comp_apply,if_true] using
          seed_pivot_renormalize_chart D x.1 (seedSymInf bTag) i (V x bTag) x.2 r nr
      · rw [pp k e]
        simpa only [J,R,Function.comp_apply,if_neg e] using Vg k
  have Sw := SwapEnd J JG T TA
  let c (x : P) (k : Sym2 B) := if k=bTag then ((V x k).2.2.2 i)⁻¹ else 1
  have sc (x : P) (k : Sym2 B) :
      (J x k).2.1=(V x k).2.1 ∧ (J x k).2.2.1=(V x k).2.2.1 ∧
      (J x k).2.2.2=c x k • (V x k).2.2.2 := by
    by_cases e : k=bTag <;> simp [J,R,c,e,seedPivotRenormalize]
  have cn : ∀ᶠ x in 𝓝 q,∀ k,c x k≠0 := nze.mono (fun x ne k=>by
    by_cases e : k=bTag
    · subst k; simpa [c] using inv_ne_zero ne
    · simp [c,e])
  have be := TI V J q c (Filter.Eventually.of_forall sc) cn
  let RP (X : F) : F := X∘σ
  let W := T∘RP
  have ae (X : F) : AnalyticAt ℂ RP X :=
    by
      apply analyticAt_pi_iff.mpr
      intro k
      let p : F→L[ℂ]E := ContinuousLinearMap.proj (σ k)
      exact p.analyticAt X
  have WA (X : F) : AnalyticAt ℂ W X := (TA (RP X)).comp (ae X)
  have se := TI (fun x k=>V x (σ k)) (fun x k=>J x (σ k)) q (fun x k=>c x (σ k))
    (Filter.Eventually.of_forall (fun x k=>sc x (σ k))) (cn.mono (fun x ne k=>ne (σ k)))
  have tr := trace T TA 0 1
  have tr' := trace W WA 0 1
  change (T∘G 0 =ᶠ[𝓝 (cp 0)] 0) ↔ (T∘V =ᶠ[𝓝 (cp 1)] 0) at tr
  change (W∘G 0 =ᶠ[𝓝 (cp 0)] 0) ↔ (W∘V =ᶠ[𝓝 (cp 1)] 0) at tr'
  rw [c0,c1] at tr tr'
  have baseReg (Q : Sym2 B) : seedHRegularAt D (seedSymInf Q) D
      (seedHzeroLabeledLift d i Q (d i:ℂ)) := by
    have good : (d i:ℂ)∉seedHzeroBadSet d i := by
      rintro ⟨k,hk,e⟩
      change -((d i:ℂ)+d k)=(d i:ℂ) at e
      have h : -(d i+d k)=d i := by exact_mod_cast e
      linarith [dp i,dp k]
    have za := seed_hzero_labeled_full_holomorphic_lift d dp dh i Q (d i:ℂ) good
    have Z0 : (seedHzeroLabeledLift d i Q (d i:ℂ)).1=0 :=
      (seed_hzero_labeled_lift_regular d dp i Q (d i:ℂ) good).2.1
    simpa only [seedHRegularAt,seed_hzero_base_update_identity,Z0] using za
  have zH : ∀ Q,(seedHzeroLabeledLift d i Q (d i:ℂ)).1=(seedBaseRates d).2 := by
    intro Q; simp only [seedHzeroLabeledLift]; split_ifs <;> rfl
  have gBase : seedHFamilyGerm D seedSymInf (seedBaseRates d)
      (fun Q=>seedHzeroLabeledLift d i Q (d i:ℂ)) (G 0) := by
    refine ⟨?_,funext (fun Q=>?_),(fun Q=>?_)⟩
    · rw [←c0]; exact ga 0
    · rw [←c0]
      simpa only [cp,Path.source] using g0 0 Q
    · rw [←c0]; exact gr 0 Q
  have kBase : seedHFamilyGerm D seedSymInf (seedBaseRates d)
      (fun Q=>seedHzeroLabeledLift d i Q (d i:ℂ)) K := by
    rw [show (fun Q=>seedHzeroLabeledLift d i Q (d i:ℂ))=
      (fun Q=>seedHzeroLabeledLift d k₀ Q (d k₀:ℂ)) from funext (seed_hzero_base_gauge_independent d i k₀)]
    exact KG
  have eg := seed_canonical_family_germ_unique D seedSymInf (seedBaseRates d) _ zH baseReg K (G 0) kBase gBase
  have eg1 : T∘K =ᶠ[𝓝 (seedBaseRates d)] T∘G 0 := eg.mono (fun _ h=>congrArg T h)
  have eg2 : W∘K =ᶠ[𝓝 (seedBaseRates d)] W∘G 0 := eg.mono (fun _ h=>congrArg W h)
  have endEq : (T∘V =ᶠ[𝓝 q] 0) ↔ (W∘V =ᶠ[𝓝 q] 0) := be.symm.trans (Sw.trans se)
  have startEq := tr.trans (endEq.trans tr'.symm)
  exact ⟨fun h=>eg2.trans (startEq.mp (eg1.symm.trans h)),
    fun h=>eg1.trans (startEq.mpr (eg2.symm.trans h))⟩

#print axioms seed_source_base_analytic_transposition
end
end LeanSuite.PPTSlot
