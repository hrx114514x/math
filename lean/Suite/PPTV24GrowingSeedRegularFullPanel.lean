import Suite.PPTV24GrowingSeedNoncollidingAnalyticPanel
import Suite.PPTV24GrowingSeedRegularOuterExchange
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_source_regular_exchange_with_all_labels
    (d : B→ℝ) (dp : ∀ b,0<d b) (hd : Function.Injective d)
    (i j : B) (ij : i≠j) :
    let D : B→ℂ := fun k=>d k
    let t₀ := -((d i:ℂ)+d j)
    let q := seedCollisionRealRates d i j
    let Q := {Q : Sym2 B // Q≠Sym2.mk (i,i) ∧ Q≠Sym2.mk (i,j)}
    ∃ A b : ℝ, 0<A ∧ 0<b ∧
      let S : Set (ℝ×ℝ) := Icc 0 A ×ˢ Icc 0 (b^2)
      ∃ L R : ℝ×ℝ→E, ContinuousOn L S ∧ ContinuousOn R S ∧
        (∀ x∈S, let s := seedMoveCoordinate q i (x.1:ℂ)
          seedFullParameterChart D i (s,L x)=((x.2:ℂ),0,0,0) ∧
          seedFullParameterChart D i (s,R x)=((x.2:ℂ),0,0,0) ∧
          ((0<x.1 ∨ 0<x.2) → (L x).2.2.1≠(R x).2.2.1 ∧ seedHRegularAt D i s (L x) ∧ seedHRegularAt D i s (R x))) ∧
        (∀ a∈Icc 0 A,
          L (a,0)=(0,D i*D j,t₀,Pi.single i 1+Pi.single j ((a:ℂ)/(t₀-q j))) ∧
          R (a,0)=(0,-(t₀+(a:ℂ))*D i-(D i)^2,t₀+(a:ℂ),Pi.single i 1)) ∧
      ∃ h : ℝ→ℂ, Continuous h ∧ h 0=(b:ℂ)^2 ∧ h 1=h 0 ∧ (∀ t,h t≠0) ∧
      ∃ X Y : ℝ→E, Continuous X ∧ Continuous Y ∧
        ((X 0=L (0,b^2) ∧ Y 0=R (0,b^2))∨(Y 0=L (0,b^2) ∧ X 0=R (0,b^2))) ∧
        X 1=Y 0 ∧ Y 1=X 0 ∧
        (∀ t, X t≠Y t ∧ seedFullParameterChart D i (q,X t)=(h t,0,0,0) ∧
          seedFullParameterChart D i (q,Y t)=(h t,0,0,0) ∧
          seedHRegularAt D i q (X t) ∧ seedHRegularAt D i q (Y t)) ∧
      ∃ G : Q→P→E, (∀ u a, a∈Icc 0 A → G u (seedMoveCoordinate q i (a:ℂ),0)=
        seedHzeroLabeledLift d i u.1 (t₀+(a:ℂ))) ∧
        (∀ u t, Continuous (fun t : ℝ=>G u (q,h t)) ∧
          seedFullParameterChart D (seedSymInf u.1) (q,G u (q,h t))=(h t,0,0,0) ∧
          seedHRegularAt D (seedSymInf u.1) q (G u (q,h t))) ∧
        ∀ u, ContinuousOn (fun x : ℝ×ℝ=>G u (seedMoveCoordinate q i (x.1:ℂ),(x.2:ℂ))) S ∧
          ∀ x∈S, seedFullParameterChart D (seedSymInf u.1)
            (seedMoveCoordinate q i (x.1:ℂ),G u (seedMoveCoordinate q i (x.1:ℂ),(x.2:ℂ)))=((x.2:ℂ),0,0,0) ∧
            seedHRegularAt D (seedSymInf u.1) (seedMoveCoordinate q i (x.1:ℂ))
              (G u (seedMoveCoordinate q i (x.1:ℂ),(x.2:ℂ))) := by
  dsimp only
  let D : B→ℂ := fun k=>d k
  let t₀ := -((d i:ℂ)+d j)
  let q := seedCollisionRealRates d i j
  let Q := {u : Sym2 B // u≠Sym2.mk (i,i) ∧ u≠Sym2.mk (i,j)}
  have di : Function.Injective D := fun _ _ e=>hd (Complex.ofReal_injective e)
  have dr : star D=D := by funext k; simp [D,Pi.star_apply]
  have qr : star q=q := by
    funext k; by_cases e : k=i
    · subst k; simp [q,seedCollisionRealRates,Pi.star_apply]
    · simp [q,seedCollisionRealRates,Pi.star_apply,Function.update_of_ne e]
  have qi : q i= -(D i+D j) := by simp [q,D,seedCollisionRealRates]
  have qj : q j≠q i := by
    rw [qi,show -(D i+D j)= -((d j:ℂ)+d i) by simp [D,add_comm]]
    exact seed_collision_other_singletons d dp hd i j j i ij.symm (fun z=>ij (z.1.symm))
  have ex (u : Q) := seed_actual_noncolliding_analytic_panel d dp hd i j u.1 u.2.1 u.2.2
  choose G ga g0 using ex
  have uni : ∀ᶠ p in 𝓝 (q,(0:ℂ)),∀ u : Q, ContinuousAt (G u) p ∧
      seedFullParameterChart D (seedSymInf u.1) (p.1,G u p)=(p.2,0,0,0) ∧
      seedHRegularAt D (seedSymInf u.1) p.1 (G u p) := by
    apply eventually_all.mpr
    intro u
    exact (ga u).mono (fun p e=>⟨e.1.continuousAt,e.2⟩)
  obtain ⟨ε,εp,εM⟩ := Metric.eventually_nhds_iff.mp uni
  let ok (h : ℂ) := dist h 0<ε
  have ok0 : ∀ᶠ h in 𝓝 (0:ℂ),ok h := Metric.ball_mem_nhds 0 εp
  obtain ⟨A,H,Ap,Hp,L,R,LC,RC,rect,split,b,bp,bH,h,hc,h0,h1,okh,X,Y,xc,yc,ends,xy,yx,realL⟩ :=
    seed_source_collision_outer_regular_exchange D q di dr qr i j ij qi qj ok ok0
  let rates (a : ℝ) := seedMoveCoordinate q i (a:ℂ)
  have rC : Continuous rates := by
    have r : Continuous (fun a : ℝ=> (a:ℂ) • (Pi.single i (1:ℂ):B→ℂ)) :=
      Complex.ofRealCLM.continuous.smul continuous_const
    exact continuous_const.add r
  have r0 : rates 0=q := by simp [rates,seedMoveCoordinate]
  have rT : Tendsto rates (𝓝 (0:ℝ)) (𝓝 q) := by rw [←r0]; exact rC.continuousAt
  have hz : ∀ᶠ a : ℝ in 𝓝 0,∀ u : Q, G u (rates a,0)=seedHzeroLabeledLift d i u.1 (t₀+(a:ℂ)) := by
    have rt : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := Complex.ofRealCLM.continuous.continuousAt
    exact eventually_all.mpr (fun u=>rt.eventually (g0 u))
  obtain ⟨δ,δp,δM⟩ := Metric.eventually_nhds_iff.mp
    ((rT.eventually (Metric.ball_mem_nhds q εp)).and hz)
  let A' := min A δ/2
  have A'p : 0<A' := half_pos (lt_min Ap δp)
  have A'A : A'≤A := by dsimp [A']; linarith [min_le_left A δ]
  have A'δ : A'<δ := by dsimp [A']; linarith [min_le_right A δ]
  let S : Set (ℝ × ℝ) := Icc 0 A' ×ˢ Icc 0 (b^2)
  have subS : S ⊆ Icc 0 A ×ˢ Icc 0 H := fun _ x=>⟨⟨x.1.1,x.1.2.trans A'A⟩,x.2.1,x.2.2.trans bH⟩
  have hb : dist (((b^2:ℝ):ℂ)) 0<ε := by
    have H := (okh 0).2
    rw [h0] at H
    rw [Complex.ofReal_pow]
    exact H
  have dom (x : ℝ) (hx : x∈Icc 0 A') : dist x 0<δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt A'δ
  have M (x : ℝ×ℝ) (hx : x∈S) : dist (rates x.1,(x.2:ℂ)) (q,0)<ε := by
    rw [Prod.dist_eq]
    apply max_lt
    · exact (δM (dom x.1 hx.1)).1
    · have ha := hx.2.1
      have e : dist (x.2:ℂ) (0:ℂ)=x.2 := by
        rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      rw [e]
      exact hx.2.2.trans_lt (by
        simpa only [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg b)] using hb)
  have N (t : ℝ) : dist (q,h t) (q,0)<ε := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using εp) (okh t).2
  have eqchart (s : B→ℂ) (x : E) (v : ℂ) (a : x.1=v)
      (u : seedCollisionPivotMap D s (seedComplexOff D s) i 1 x=(x.2.2.1,0,0,0)) :
      seedFullParameterChart D i (s,x)=(v,0,0,0) := by
    have e : (seedCollisionPivotMap D s (seedComplexOff D s) i 1 x).2=0 := congrArg Prod.snd u
    exact Prod.ext a e
  refine ⟨A',b,A'p,bp,L,R,LC.mono subS,RC.mono subS,?_,?_,h,hc,h0,h1,fun t=>(okh t).1,
    X,Y,xc,yc,ends,xy,yx,?_,G,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,s,t,ne⟩ := rect x (subS hx)
    exact ⟨eqchart _ _ _ a s,eqchart _ _ _ b t,ne⟩
  · exact fun a ha=>split a ⟨ha.1,ha.2.trans A'A⟩
  · intro t
    obtain ⟨ne,a,b,s,u,rg,sg⟩ := realL t
    exact ⟨ne,eqchart _ _ _ a s,eqchart _ _ _ b u,rg,sg⟩
  · exact fun u a ha=>(δM (dom a ha)).2 u
  · intro u t
    have gc : Continuous (fun t : ℝ=>G u (q,h t)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact ContinuousAt.comp (f:=fun t : ℝ=>(q,h t)) (g:=G u) (εM (N y) u).1
        (continuous_const.prodMk hc).continuousAt
    exact ⟨gc,(εM (N t) u).2⟩
  · intro u
    refine ⟨?_,fun x hx=>(εM (M x hx) u).2⟩
    intro x hx
    have aC : Continuous (fun x : ℝ×ℝ=>(rates x.1,(x.2:ℂ))) :=
      (rC.comp continuous_fst).prodMk (Complex.ofRealCLM.continuous.comp continuous_snd)
    exact (ContinuousAt.comp (f:=fun x : ℝ×ℝ=>(rates x.1,(x.2:ℂ))) (g:=G u)
      (εM (M x hx) u).1 aC.continuousAt).continuousWithinAt

#print axioms seed_source_regular_exchange_with_all_labels
end
end LeanSuite.PPTSlot
