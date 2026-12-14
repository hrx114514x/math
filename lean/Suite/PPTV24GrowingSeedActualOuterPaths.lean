import Suite.PPTV24GrowingSeedActualPositiveCurvature
import Suite.PPTV24GrowingSeedRealFoldRectangle
import Suite.PPTV24GrowingSeedContinuousOuterPaths
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
theorem seed_source_collision_actual_outer_paths (d s : B→ℂ)
    (hd : Function.Injective d) (rd : star d=d) (rs : star s=s) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ A H : ℝ, 0<A ∧ 0<H ∧
      let S : Set (ℝ × ℝ) := Icc 0 A ×ˢ Icc 0 H
      ∃ L R : ℝ × ℝ→E, ContinuousOn L S ∧ ContinuousOn R S ∧
        (∀ x∈S, let q := seedMoveCoordinate s i (x.1:ℂ)
          (L x).1=(x.2:ℂ) ∧ (R x).1=(x.2:ℂ) ∧
          seedCollisionPivotMap d q (seedComplexOff d q) i 1 (L x)=((L x).2.2.1,0,0,0) ∧
          seedCollisionPivotMap d q (seedComplexOff d q) i 1 (R x)=((R x).2.2.1,0,0,0) ∧
          ((0<x.1 ∨ 0<x.2) → (L x).2.2.1≠(R x).2.2.1)) ∧
        ∀ a∈Icc 0 A, (L (a,0)).2.2.1=t₀ ∧ (R (a,0)).2.2.1=t₀+(a:ℂ) := by
  dsimp only
  let t := -(d i+d j)
  obtain ⟨g,gc,g0,ge,gr,gz,hc,st,cv⟩ :=
    seed_source_collision_actual_positive_curvature d s hd rd rs i j ij si sj
  let rc (x : ℝ × ℝ) : ℂ × ℂ := (x.1,x.2)
  let F (a v : ℝ) := (g (a,v)).1.re
  have rt : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := Complex.ofRealCLM.continuous.continuousAt
  have rg : ∀ᶠ a : ℝ in 𝓝 0,F a 0=0 ∧ F a a=0 := by
    filter_upwards [rt.eventually gz] with a x
    exact ⟨by simpa [F] using congrArg Complex.re x.1, by simpa [F] using congrArg Complex.re x.2⟩
  have rC : Continuous rc := (Complex.ofRealCLM.continuous.comp continuous_fst).prodMk
    (Complex.ofRealCLM.continuous.comp continuous_snd)
  have Rt : Tendsto rc (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℂ × ℂ)) := rC.continuousAt
  let P (x : ℝ×ℝ) :=
    let q := seedMoveCoordinate s i (x.1:ℂ)
    ContinuousAt (g∘rc) x ∧ (g (rc x)).1=(F x.1 x.2:ℂ) ∧
       seedCollisionPivotMap d q (seedComplexOff d q) i 1 (g (rc x))=(t+(x.2:ℂ),0,0,0)
  have pe : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), P x := by
    filter_upwards [Rt.eventually ge,gr,Rt.eventually gc.eventually_analyticAt] with x e r a
    have cX : ContinuousAt (g∘rc) x := a.continuousAt.comp rC.continuousAt
    have rr : star (g (rc x)).1=(g (rc x)).1 := congrArg Prod.fst r
    obtain ⟨k,kk⟩ := Complex.conj_eq_iff_real.mp rr
    refine ⟨cX,?_,e⟩
    change (g (rc x)).1=(((g (rc x)).1.re):ℂ)
    rw [kk,Complex.ofReal_re]
  obtain ⟨A,r,H,Ap,Ar,Hp,fc,vx,zz,lev,pp⟩ := seed_real_fold_rectangle_data F hc rg st cv P pe
  obtain ⟨l,r',lc,rc',ots,hs⟩ := seed_real_continuous_outer_root_paths F A r H Ap.le Ar Hp.le
    fc vx (fun a ha=>(zz a ha).1) (fun a ha=>(zz a ha).2) st
    (fun a ha=>(lev a ha).1) (fun a ha=>(lev a ha).2)
  let S : Set (ℝ×ℝ) := Icc 0 A ×ˢ Icc 0 H
  let oL (x : ℝ×ℝ) := (x.1,l x)
  let oR (x : ℝ×ℝ) := (x.1,r' x)
  have lM : MapsTo oL S (Icc 0 A ×ˢ Icc (-r) r) := by
    intro x hx
    have q := (ots x hx).1
    exact ⟨hx.1,q.1,q.2.trans (Ap.trans Ar).le⟩
  have rM : MapsTo oR S (Icc 0 A ×ˢ Icc (-r) r) := by
    intro x hx
    have q := (ots x hx).2.1
    exact ⟨hx.1,by linarith [hx.1.1,q.1,Ap,Ar],q.2⟩
  have cG : ContinuousOn (g∘rc) (Icc 0 A ×ˢ Icc (-r) r) := by
    intro x hx; exact (pp x hx).1.continuousWithinAt
  refine ⟨A,H,Ap,Hp,(g∘rc)∘oL,(g∘rc)∘oR,
    cG.comp (continuous_fst.continuousOn.prodMk lc) lM,
    cG.comp (continuous_fst.continuousOn.prodMk rc') rM,?_,?_⟩
  · intro x hx
    obtain ⟨le,re,lh,rh⟩ := ots x hx
    have LP := pp (oL x) (lM hx)
    have RP := pp (oR x) (rM hx)
    have eqL : (((g∘rc)∘oL) x).2.2.1 = t+(l x:ℂ) := congrArg Prod.fst LP.2.2
    have eqR : (((g∘rc)∘oR) x).2.2.1 = t+(r' x:ℂ) := congrArg Prod.fst RP.2.2
    refine ⟨LP.2.1.trans (congrArg Complex.ofReal lh), RP.2.1.trans (congrArg Complex.ofReal rh),
      ?_,?_,?_⟩
    · rw [eqL]; exact LP.2.2
    · rw [eqR]; exact RP.2.2
    · intro h e
      have eLR : l x=r' x := Complex.ofReal_injective (add_left_cancel (eqL.symm.trans (e.trans eqR)))
      have lx : l x=0 := le_antisymm le.2 (by rw [eLR]; exact hx.1.1.trans re.1)
      rcases h with h|h
      · linarith [re.1]
      · have Q := (zz x.1 hx.1).1
        rw [lx,Q] at lh
        linarith
  · intro a ha
    have hx : (a,(0:ℝ))∈S := ⟨ha,le_rfl,Hp.le⟩
    have hL : (g (rc (oL (a,0)))).2.2.1=t+(l (a,0):ℂ) := congrArg Prod.fst (pp _ (lM hx)).2.2
    have hR : (g (rc (oR (a,0)))).2.2.1=t+(r' (a,0):ℂ) := congrArg Prod.fst (pp _ (rM hx)).2.2
    rw [(hs a ha).1] at hL
    rw [(hs a ha).2] at hR
    exact ⟨by simpa only [Complex.ofReal_zero,add_zero] using hL,hR⟩

#print axioms seed_source_collision_actual_outer_paths
end
end LeanSuite.PPTSlot
