import Suite.PPTV24GrowingSeedActualCurvatureWithFold
import Suite.PPTV24GrowingSeedHalfTurnAllSmall
import Suite.PPTV24GrowingSeedRealFoldRectangle
import Suite.PPTV24GrowingSeedContinuousOuterPaths
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
theorem seed_source_collision_outer_paths_with_exchange (d s : B→ℂ)
    (hd : Function.Injective d) (rd : star d=d) (rs : star s=s) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i)
    (ok : ℂ→Prop) (ok0 : ∀ᶠ h : ℂ in 𝓝 0, ok h) :
    let t₀ := -(d i+d j)
    ∃ A H : ℝ, 0<A ∧ 0<H ∧
      let S : Set (ℝ × ℝ) := Icc 0 A ×ˢ Icc 0 H
      ∃ L R : ℝ × ℝ→E, ContinuousOn L S ∧ ContinuousOn R S ∧
        (∀ x∈S, let q := seedMoveCoordinate s i (x.1:ℂ)
          (L x).1=(x.2:ℂ) ∧ (R x).1=(x.2:ℂ) ∧
          seedCollisionPivotMap d q (seedComplexOff d q) i 1 (L x)=((L x).2.2.1,0,0,0) ∧
          seedCollisionPivotMap d q (seedComplexOff d q) i 1 (R x)=((R x).2.2.1,0,0,0) ∧
          ((0<x.1 ∨ 0<x.2) → (L x).2.2.1≠(R x).2.2.1)) ∧
        (∀ a∈Icc 0 A, (L (a,0)).2.2.1=t₀ ∧ (R (a,0)).2.2.1=t₀+(a:ℂ)) ∧
        ∃ b : ℝ, 0<b ∧ b^2≤H ∧
          ∃ h : ℝ→ℂ, Continuous h ∧ h 0=(b:ℂ)^2 ∧ h 1=h 0 ∧ (∀ t, h t≠0 ∧ ok (h t)) ∧
          ∃ X Y : ℝ→E, Continuous X ∧ Continuous Y ∧
            ((X 0=L (0,b^2) ∧ Y 0=R (0,b^2)) ∨ (Y 0=L (0,b^2) ∧ X 0=R (0,b^2))) ∧
            X 1=Y 0 ∧ Y 1=X 0 ∧
            ∀ t : ℝ, X t≠Y t ∧ (X t).1=h t ∧ (Y t).1=h t ∧
              seedCollisionPivotMap d s (seedComplexOff d s) i 1 (X t)=((X t).2.2.1,0,0,0) ∧
              seedCollisionPivotMap d s (seedComplexOff d s) i 1 (Y t)=((Y t).2.2.1,0,0,0) := by
  dsimp only
  let t := -(d i+d j)
  obtain ⟨g,gc,g0,ge,gr,gz,hc,st,cv,u,ua,u0,uf⟩ :=
    seed_source_collision_actual_curvature_with_fold d s hd rd rs i j ij si sj
  let k (v : ℂ) : ℂ × ℂ := (0,v)
  have kC : Continuous k := continuous_const.prodMk continuous_id
  have kT : Tendsto k (𝓝 (0:ℂ)) (𝓝 (0:ℂ × ℂ)) := kC.continuousAt
  let c := (d j-d i)/(t-s j)
  have c0 : c≠0 := div_ne_zero (sub_ne_zero.mpr (fun e=>ij (hd e).symm))
    (sub_ne_zero.mpr (fun e=>sj (e.symm.trans si.symm)))
  have q0 (v : ℂ) : seedMoveCoordinate s i (0:ℂ)=s := by
    funext b
    by_cases e : b=i
    · subst b; simp [seedMoveCoordinate]
    · simp [seedMoveCoordinate,e]
  let good (v : ℂ) :=
    ContinuousAt (g∘k) v ∧
    seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g (k v))=(t+v,0,0,0) ∧
    (g (k v)).1=v^2*u v ∧ ok (g (k v)).1
  have ht : Tendsto (fun v=>(g (k v)).1) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have ht' : Tendsto (fun x=>(g x).1) (𝓝 (0:ℂ × ℂ)) (𝓝 ((g 0).1)) := gc.continuousAt.fst
    rw [show (g 0).1=0 from congrArg Prod.fst g0] at ht'
    exact ht'.comp kT
  have good0 : ∀ᶠ v in 𝓝 (0:ℂ), good v := by
    filter_upwards [kT.eventually gc.eventually_analyticAt,kT.eventually ge,uf,ht.eventually ok0] with v a e f vOK
    exact ⟨a.continuousAt.comp kC.continuousAt,by simpa only [k,Prod.fst,Prod.snd,q0 v] using e,f,vOK⟩
  obtain ⟨Z,Z0,halves⟩ :=
    seed_complex_local_half_turn_exchange_all_small u _ c ua.hasStrictFDerivAt.hasStrictDerivAt c0 u0.symm good good0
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
       seedCollisionPivotMap d q (seedComplexOff d q) i 1 (g (rc x))=(t+(x.2:ℂ),0,0,0) ∧
       ((x.2:ℂ)∈Z ∧ (g (k (x.2:ℂ))).1=(x.2:ℂ)^2*u (x.2:ℂ))
  have pe : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), P x := by
    have vz : Tendsto (fun x : ℝ × ℝ => (x.2:ℂ)) (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℂ)) :=
      (Complex.ofRealCLM.continuous.comp continuous_snd).continuousAt
    filter_upwards [Rt.eventually ge,gr,Rt.eventually gc.eventually_analyticAt,vz.eventually Z0,vz.eventually uf]
      with x e r a vZ vF
    have cX : ContinuousAt (g∘rc) x := a.continuousAt.comp rC.continuousAt
    have rr : star (g (rc x)).1=(g (rc x)).1 := congrArg Prod.fst r
    obtain ⟨k,kk⟩ := Complex.conj_eq_iff_real.mp rr
    refine ⟨cX,?_,e,vZ,vF⟩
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
    cG.comp (continuous_fst.continuousOn.prodMk rc') rM,?_,?_,?_⟩
  · intro x hx
    obtain ⟨le,re,lh,rh⟩ := ots x hx
    have LP := pp (oL x) (lM hx)
    have RP := pp (oR x) (rM hx)
    have eqL : (((g∘rc)∘oL) x).2.2.1 = t+(l x:ℂ) := congrArg Prod.fst LP.2.2.1
    have eqR : (((g∘rc)∘oR) x).2.2.1 = t+(r' x:ℂ) := congrArg Prod.fst RP.2.2.1
    refine ⟨LP.2.1.trans (congrArg Complex.ofReal lh), RP.2.1.trans (congrArg Complex.ofReal rh),
      ?_,?_,?_⟩
    · rw [eqL]; exact LP.2.2.1
    · rw [eqR]; exact RP.2.2.1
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
    have hL : (g (rc (oL (a,0)))).2.2.1=t+(l (a,0):ℂ) := congrArg Prod.fst (pp _ (lM hx)).2.2.1
    have hR : (g (rc (oR (a,0)))).2.2.1=t+(r' (a,0):ℂ) := congrArg Prod.fst (pp _ (rM hx)).2.2.1
    rw [(hs a ha).1] at hL
    rw [(hs a ha).2] at hR
    exact ⟨by simpa only [Complex.ofReal_zero,add_zero] using hL,hR⟩

  · have small : ∀ᶠ b : ℝ in 𝓝 0, b^2<H := by
      have cP : Continuous (fun b : ℝ => b^2) := continuous_id.pow 2
      have T : Tendsto (fun b : ℝ=>b^2) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
        have T' : Tendsto (fun b : ℝ=>b^2) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)^2)) := cP.continuousAt
        simpa only [zero_pow (by decide : (2:ℕ)≠0)] using T'
      exact T.eventually (Iio_mem_nhds Hp)
    haveI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have bE : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0<b ∧ b^2<H ∧
        ∃ X Y : ℝ→ℂ, Continuous X ∧ Continuous Y ∧
        (∀ t : ℝ, let z := (((b:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))^2)
          (X t)^2*u (X t)=z ∧ (Y t)^2*u (Y t)=z ∧ X t≠Y t ∧ good (X t) ∧ good (Y t)) ∧
        X 1=Y 0 ∧ Y 1=X 0 ∧
        ∀ z∈Z,z^2*u z=(b:ℂ)^2 → z=X 0 ∨ z=Y 0 := by
      filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds,
        halves.filter_mono nhdsWithin_le_nhds] with b bp bs be
      exact ⟨bp,bs,be bp⟩
    obtain ⟨b,bp,bs,X,Y,xc,yc,swap,xy,yx,cov⟩ := bE.exists
    let h (t : ℝ) := (((b:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))^2)
    have hC : Continuous h := by unfold h; fun_prop
    have h0 : h 0=(b:ℂ)^2 := by simp [h]
    have hh : h 1=h 0 := by simp [h,Complex.exp_pi_mul_I]
    let xb : ℝ×ℝ := (0,b^2)
    have xbM : xb∈S := ⟨⟨le_rfl,Ap.le⟩,sq_nonneg b,bs.le⟩
    have lb := pp (oL xb) (lM xbM)
    have rb := pp (oR xb) (rM xbM)
    have lh : (g (k (l xb:ℂ))).1=(b:ℂ)^2 := by
      rw [←Complex.ofReal_pow]
      exact lb.2.1.trans (congrArg Complex.ofReal (ots xb xbM).2.2.1)
    have rh : (g (k (r' xb:ℂ))).1=(b:ℂ)^2 := by
      rw [←Complex.ofReal_pow]
      exact rb.2.1.trans (congrArg Complex.ofReal (ots xb xbM).2.2.2)
    have lx := cov _ lb.2.2.2.1 (lb.2.2.2.2.symm.trans lh)
    have rx := cov _ rb.2.2.2.1 (rb.2.2.2.2.symm.trans rh)
    have lr : (l xb:ℂ)≠(r' xb:ℂ) := by
      intro e
      have J := Complex.ofReal_injective e
      have ss := (ots xb xbM).1.2
      have rr := (ots xb xbM).2.1.1
      have lz : l xb=0 := le_antisymm ss (by rw [J]; exact rr)
      have hl := (ots xb xbM).2.2.1
      rw [lz,(zz 0 xbM.1).1] at hl
      have bp2 : 0<b^2 := sq_pos_of_pos bp
      exact bp2.ne' hl.symm
    have orient :
        (X 0=(l xb:ℂ) ∧ Y 0=(r' xb:ℂ)) ∨ (Y 0=(l xb:ℂ) ∧ X 0=(r' xb:ℂ)) := by
      rcases lx with lX|lY <;> rcases rx with rX|rY
      · exact False.elim (lr (lX.trans rX.symm))
      · exact Or.inl ⟨lX.symm,rY.symm⟩
      · exact Or.inr ⟨lY.symm,rX.symm⟩
      · exact False.elim (lr (lY.trans rY.symm))
    have nx : ∀ t : ℝ, h t≠0 ∧ ok (h t) := by
      intro t
      have eqh : (g (k (X t))).1=h t := (swap t).2.2.2.1.2.2.1.trans (swap t).1
      refine ⟨?_,eqh ▸ (swap t).2.2.2.1.2.2.2⟩
      unfold h
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast bp.ne') (Complex.exp_ne_zero _))
    refine ⟨b,bp,bs.le,h,hC,h0,hh,nx,(g∘k)∘X,(g∘k)∘Y,?_,?_,?_,
      congrArg (g∘k) xy,congrArg (g∘k) yx,?_⟩
    · exact continuous_iff_continuousAt.mpr fun t=> (swap t).2.2.2.1.1.comp xc.continuousAt
    · exact continuous_iff_continuousAt.mpr fun t=> (swap t).2.2.2.2.1.comp yc.continuousAt
    · rcases orient with o|o
      · exact Or.inl ⟨congrArg (g∘k) o.1,congrArg (g∘k) o.2⟩
      · exact Or.inr ⟨congrArg (g∘k) o.1,congrArg (g∘k) o.2⟩
    · intro t
      obtain ⟨ax,ay,nxy,gx,gy⟩ := swap t
      have tx : (g (k (X t))).2.2.1=-(d i+d j)+X t := congrArg Prod.fst gx.2.1
      have ty : (g (k (Y t))).2.2.1=-(d i+d j)+Y t := congrArg Prod.fst gy.2.1
      refine ⟨?_,gx.2.2.1.trans ax,gy.2.2.1.trans ay,?_,?_⟩
      · intro e
        exact nxy (add_left_cancel (tx.symm.trans ((congrArg (fun b : E=>b.2.2.1) e).trans ty)))
      · change seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g (k (X t)))=
          ((g (k (X t))).2.2.1,0,0,0)
        rw [tx]; exact gx.2.1
      · change seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g (k (Y t)))=
          ((g (k (Y t))).2.2.1,0,0,0)
        rw [ty]; exact gy.2.1

#print axioms seed_source_collision_outer_paths_with_exchange
end
end LeanSuite.PPTSlot
