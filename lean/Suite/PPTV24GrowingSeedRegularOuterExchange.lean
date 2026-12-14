import Suite.PPTV24GrowingSeedExactCurvatureWithFold
import Suite.PPTV24GrowingSeedScalarPairGerm
import Suite.PPTV24GrowingSeedConvexRootDerivative
import Suite.PPTV24GrowingSeedAxisDerivative
import Suite.PPTV24GrowingSeedPuncturedFoldDerivative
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
theorem seed_source_collision_outer_regular_exchange (d s : B→ℂ)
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
          ((0<x.1 ∨ 0<x.2) → (L x).2.2.1≠(R x).2.2.1 ∧ seedHRegularAt d i q (L x) ∧ seedHRegularAt d i q (R x))) ∧
        (∀ a∈Icc 0 A,
          L (a,0)=(0,d i*d j,t₀,Pi.single i 1+Pi.single j ((a:ℂ)/(t₀-s j))) ∧
          R (a,0)=(0,-(t₀+(a:ℂ))*d i-(d i)^2,t₀+(a:ℂ),Pi.single i 1)) ∧
        ∃ b : ℝ, 0<b ∧ b^2≤H ∧
          ∃ h : ℝ→ℂ, Continuous h ∧ h 0=(b:ℂ)^2 ∧ h 1=h 0 ∧ (∀ t, h t≠0 ∧ ok (h t)) ∧
          ∃ X Y : ℝ→E, Continuous X ∧ Continuous Y ∧
            ((X 0=L (0,b^2) ∧ Y 0=R (0,b^2)) ∨ (Y 0=L (0,b^2) ∧ X 0=R (0,b^2))) ∧
            X 1=Y 0 ∧ Y 1=X 0 ∧
            ∀ t : ℝ, X t≠Y t ∧ (X t).1=h t ∧ (Y t).1=h t ∧
              seedCollisionPivotMap d s (seedComplexOff d s) i 1 (X t)=((X t).2.2.1,0,0,0) ∧
              seedCollisionPivotMap d s (seedComplexOff d s) i 1 (Y t)=((Y t).2.2.1,0,0,0) ∧
              seedHRegularAt d i s (X t) ∧ seedHRegularAt d i s (Y t) := by
  dsimp only
  let t := -(d i+d j)
  obtain ⟨g,gc,g0,ge,gr,gz,hc,st,cv,u,ua,u0,uf⟩ :=
    seed_source_collision_exact_curvature_with_fold d s hd rd rs i j ij si sj
  have greg := seed_source_scalar_chart_regular_at_derivative d s hd i j ij si sj g gc g0 ge
  have un : u 0≠0 := by
    rw [u0]
    exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr (fun e=>ij (hd e).symm))
      (sub_ne_zero.mpr (fun e=>sj (e.symm.trans si.symm))))
  have fp : ∀ᶠ v : ℂ in 𝓝 0,v≠0 → deriv (fun z : ℂ=>(g (0,z)).1) v≠0 :=
    seed_quadratic_fold_punctured_derivative _ u ua un uf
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
    (g (k v)).1=v^2*u v ∧ ok (g (k v)).1 ∧ (v≠0 → seedHRegularAt d i s (g (k v)))
  have ht : Tendsto (fun v=>(g (k v)).1) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have ht' : Tendsto (fun x=>(g x).1) (𝓝 (0:ℂ × ℂ)) (𝓝 ((g 0).1)) := gc.continuousAt.fst
    rw [show (g 0).1=0 from congrArg Prod.fst g0] at ht'
    exact ht'.comp kT
  have good0 : ∀ᶠ v in 𝓝 (0:ℂ), good v := by
    filter_upwards [kT.eventually gc.eventually_analyticAt,kT.eventually ge,uf,ht.eventually ok0,kT.eventually greg,fp] with v a e f vOK gR pR
    exact ⟨a.continuousAt.comp kC.continuousAt,by simpa only [k,Prod.fst,Prod.snd,q0 v] using e,f,vOK,fun nv=>by simpa only [k,Prod.fst,Prod.snd,q0 v] using gR (pR nv)⟩
  obtain ⟨Z,Z0,halves⟩ :=
    seed_complex_local_half_turn_exchange_all_small u _ c ua.hasStrictFDerivAt.hasStrictDerivAt c0 u0.symm good good0
  let rc (x : ℝ × ℝ) : ℂ × ℂ := (x.1,x.2)
  let F (a v : ℝ) := (g (a,v)).1.re
  have rt : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := Complex.ofRealCLM.continuous.continuousAt
  have rg : ∀ᶠ a : ℝ in 𝓝 0,F a 0=0 ∧ F a a=0 := by
    filter_upwards [rt.eventually gz] with a x
    exact ⟨by simpa [F] using congrArg (fun m : E=>m.1.re) x.1,
      by simpa [F] using congrArg (fun m : E=>m.1.re) x.2⟩
  have rC : Continuous rc := (Complex.ofRealCLM.continuous.comp continuous_fst).prodMk
    (Complex.ofRealCLM.continuous.comp continuous_snd)
  have Rt : Tendsto rc (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℂ × ℂ)) := rC.continuousAt
  let P (x : ℝ×ℝ) :=
    let q := seedMoveCoordinate s i (x.1:ℂ)
    ContinuousAt (g∘rc) x ∧ (g (rc x)).1=(F x.1 x.2:ℂ) ∧
       seedCollisionPivotMap d q (seedComplexOff d q) i 1 (g (rc x))=(t+(x.2:ℂ),0,0,0) ∧
       ((x.2:ℂ)∈Z ∧ (g (k (x.2:ℂ))).1=(x.2:ℂ)^2*u (x.2:ℂ)) ∧
       AnalyticAt ℂ g (rc x) ∧
       (deriv (fun v : ℂ=>(g ((x.1:ℂ),v)).1) (x.2:ℂ)≠0 →
         seedHRegularAt d i q (g (rc x)))
  have pe : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), P x := by
    have vz : Tendsto (fun x : ℝ × ℝ => (x.2:ℂ)) (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℂ)) :=
      (Complex.ofRealCLM.continuous.comp continuous_snd).continuousAt
    filter_upwards [Rt.eventually ge,gr,Rt.eventually gc.eventually_analyticAt,vz.eventually Z0,vz.eventually uf,Rt.eventually greg]
      with x e r a vZ vF rg
    have cX : ContinuousAt (g∘rc) x := a.continuousAt.comp rC.continuousAt
    have rr : star (g (rc x)).1=(g (rc x)).1 := congrArg Prod.fst r
    obtain ⟨k,kk⟩ := Complex.conj_eq_iff_real.mp rr
    refine ⟨cX,?_,e,⟨vZ,vF⟩,a,rg⟩
    change (g (rc x)).1=(((g (rc x)).1.re):ℂ)
    rw [kk,Complex.ofReal_re]
  obtain ⟨A,r,H,Ap,Ar,Hp,fc,vx,zz,lev,pp⟩ := seed_real_fold_rectangle_data F hc rg st cv P pe
  have splitA : ∀ᶠ a : ℝ in 𝓝 0,
      g ((a:ℂ),0)=(0,d i*d j,t,Pi.single i 1+Pi.single j ((a:ℂ)/(t-s j))) ∧
      g ((a:ℂ),(a:ℂ))=(0,-(t+(a:ℂ))*d i-(d i)^2,t+(a:ℂ),Pi.single i 1) := rt.eventually gz
  obtain ⟨dA,dAp,dAM⟩ := Metric.eventually_nhds_iff.mp splitA
  let A' := min A dA/2
  have A'p : 0<A' := half_pos (lt_min Ap dAp)
  have A'A : A'≤A := by dsimp [A']; linarith [min_le_left A dA]
  have A'D : A'<dA := by dsimp [A']; linarith [min_le_right A dA]
  have Smono : Icc (0:ℝ) A' ×ˢ Icc (-r) r ⊆ Icc (0:ℝ) A ×ˢ Icc (-r) r :=
    fun x hx=>⟨⟨hx.1.1,hx.1.2.trans A'A⟩,hx.2⟩
  have A'r : A'<r := A'A.trans_lt Ar
  have fc' := fc.mono Smono
  have vx' (a : ℝ) (ha : a∈Icc 0 A') := vx a ⟨ha.1,ha.2.trans A'A⟩
  have zz' (a : ℝ) (ha : a∈Icc 0 A') := zz a ⟨ha.1,ha.2.trans A'A⟩
  have lev' (a : ℝ) (ha : a∈Icc 0 A') := lev a ⟨ha.1,ha.2.trans A'A⟩
  have pp' (x : ℝ×ℝ) (hx : x∈Icc 0 A' ×ˢ Icc (-r) r) := pp x (Smono hx)
  clear fc vx zz lev pp
  obtain ⟨l,r',lc,rc',ots,hs⟩ := seed_real_continuous_outer_root_paths F A' r H A'p.le A'r Hp.le
    fc' vx' (fun a ha=>(zz' a ha).1) (fun a ha=>(zz' a ha).2) st
    (fun a ha=>(lev' a ha).1) (fun a ha=>(lev' a ha).2)
  let S : Set (ℝ×ℝ) := Icc 0 A' ×ˢ Icc 0 H
  let oL (x : ℝ×ℝ) := (x.1,l x)
  let oR (x : ℝ×ℝ) := (x.1,r' x)
  have lM : MapsTo oL S (Icc 0 A' ×ˢ Icc (-r) r) := by
    intro x hx
    have q := (ots x hx).1
    exact ⟨hx.1,q.1,q.2.trans (A'p.trans A'r).le⟩
  have rM : MapsTo oR S (Icc 0 A' ×ˢ Icc (-r) r) := by
    intro x hx
    have q := (ots x hx).2.1
    exact ⟨hx.1,by linarith [hx.1.1,q.1,A'p,A'r],q.2⟩
  have cG : ContinuousOn (g∘rc) (Icc 0 A' ×ˢ Icc (-r) r) := by
    intro x hx; exact (pp' x hx).1.continuousWithinAt
  refine ⟨A',H,A'p,Hp,(g∘rc)∘oL,(g∘rc)∘oR,
    cG.comp (continuous_fst.continuousOn.prodMk lc) lM,
    cG.comp (continuous_fst.continuousOn.prodMk rc') rM,?_,?_,?_⟩
  · intro x hx
    obtain ⟨le,re,lh,rh⟩ := ots x hx
    have LP := pp' (oL x) (lM hx)
    have RP := pp' (oR x) (rM hx)
    have eqL : (((g∘rc)∘oL) x).2.2.1 = t+(l x:ℂ) := congrArg Prod.fst LP.2.2.1
    have eqR : (((g∘rc)∘oR) x).2.2.1 = t+(r' x:ℂ) := congrArg Prod.fst RP.2.2.1
    refine ⟨LP.2.1.trans (congrArg Complex.ofReal lh), RP.2.1.trans (congrArg Complex.ofReal rh),
      ?_,?_,?_⟩
    · rw [eqL]; exact LP.2.2.1
    · rw [eqR]; exact RP.2.2.1
    · intro away
      refine ⟨?_,?_,?_⟩
      · intro e
        have h := away
        have eLR : l x=r' x := Complex.ofReal_injective (add_left_cancel (eqL.symm.trans (e.trans eqR)))
        have lx : l x=0 := le_antisymm le.2 (by rw [eLR]; exact hx.1.1.trans re.1)
        rcases h with h|h
        · linarith [re.1]
        · have Q := (zz' x.1 hx.1).1
          rw [lx,Q] at lh
          linarith
      all_goals
        have realD (v : ℝ) (a : AnalyticAt ℂ g ((x.1:ℂ),(v:ℂ))) :
            HasDerivAt (F x.1) (deriv (fun w : ℂ=>(g ((x.1:ℂ),w)).1) (v:ℂ)).re v := by
          let jp (w : ℂ) : ℂ × ℂ := ((x.1:ℂ),w)
          have ja : AnalyticAt ℂ jp (v:ℂ) := analyticAt_const.prod analyticAt_id
          have gc' : AnalyticAt ℂ (g∘jp) (v:ℂ) := a.comp ja
          let pr := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
          have pa : AnalyticAt ℂ (pr∘g∘jp) (v:ℂ) :=
            AnalyticAt.comp (f:=g∘jp) (g:=pr) (pr.analyticAt _) gc'
          exact seed_real_axis_has_derivative _ v pa
        have LA := realD (l x) LP.2.2.2.2.1
        have RA := realD (r' x) RP.2.2.2.2.1
        have ⟨ln,rn⟩ := seed_real_outer_roots_derivatives_nonzero (F x.1) r x.1 x.2 _ _
          (A'p.trans A'r) hx.1.1 (hx.1.2.trans A'r.le) hx.2.1 away (vx' _ hx.1)
          le re lh rh (zz' _ hx.1).1 (zz' _ hx.1).2 LA.differentiableAt RA.differentiableAt
      · apply LP.2.2.2.2.2
        intro ee
        rw [LA.deriv,ee,Complex.zero_re] at ln
        exact (lt_irrefl 0) ln
      · apply RP.2.2.2.2.2
        intro ee
        rw [RA.deriv,ee,Complex.zero_re] at rn
        exact (lt_irrefl 0) rn
  · intro a ha
    have dA' : dist a 0<dA := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
      exact ha.2.trans_lt A'D
    obtain ⟨sL,sR⟩ := dAM dA'
    change g ((a:ℂ),(l (a,0):ℂ))=_ ∧ g ((a:ℂ),(r' (a,0):ℂ))=_
    rw [(hs a ha).1,(hs a ha).2,Complex.ofReal_zero]
    exact ⟨sL,sR⟩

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
    have xbM : xb∈S := ⟨⟨le_rfl,A'p.le⟩,sq_nonneg b,bs.le⟩
    have lb := pp' (oL xb) (lM xbM)
    have rb := pp' (oR xb) (rM xbM)
    have lh : (g (k (l xb:ℂ))).1=(b:ℂ)^2 := by
      rw [←Complex.ofReal_pow]
      exact lb.2.1.trans (congrArg Complex.ofReal (ots xb xbM).2.2.1)
    have rh : (g (k (r' xb:ℂ))).1=(b:ℂ)^2 := by
      rw [←Complex.ofReal_pow]
      exact rb.2.1.trans (congrArg Complex.ofReal (ots xb xbM).2.2.2)
    have lx := cov _ lb.2.2.2.1.1 (lb.2.2.2.1.2.symm.trans lh)
    have rx := cov _ rb.2.2.2.1.1 (rb.2.2.2.1.2.symm.trans rh)
    have lr : (l xb:ℂ)≠(r' xb:ℂ) := by
      intro e
      have J := Complex.ofReal_injective e
      have ss := (ots xb xbM).1.2
      have rr := (ots xb xbM).2.1.1
      have lz : l xb=0 := le_antisymm ss (by rw [J]; exact rr)
      have hl := (ots xb xbM).2.2.1
      rw [lz,(zz' 0 xbM.1).1] at hl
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
      refine ⟨?_,eqh ▸ (swap t).2.2.2.1.2.2.2.1⟩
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
      refine ⟨?_,gx.2.2.1.trans ax,gy.2.2.1.trans ay,?_,?_,?_,?_⟩
      · intro e
        exact nxy (add_left_cancel (tx.symm.trans ((congrArg (fun b : E=>b.2.2.1) e).trans ty)))
      · change seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g (k (X t)))=
          ((g (k (X t))).2.2.1,0,0,0)
        rw [tx]; exact gx.2.1
      · change seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g (k (Y t)))=
          ((g (k (Y t))).2.2.1,0,0,0)
        rw [ty]; exact gy.2.1
      · apply gx.2.2.2.2
        intro v
        have e : (X t)^2*u (X t)=h t := ax
        exact (nx t).1 (e.symm.trans (by simp [v]))
      · apply gy.2.2.2.2
        intro v
        have e : (Y t)^2*u (Y t)=h t := ay
        exact (nx t).1 (e.symm.trans (by simp [v]))

#print axioms seed_source_collision_outer_regular_exchange
end
end LeanSuite.PPTSlot
