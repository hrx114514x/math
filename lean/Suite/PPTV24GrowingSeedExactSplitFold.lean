import Suite.PPTV24GrowingSeedActualFold
import Suite.PPTV24GrowingSeedTwoParameterChart
import Suite.PPTV24GrowingSeedParametricLocalInjection
import Suite.PPTV24GrowingSeedConjugation
import Suite.PPTV24GrowingSeedComplexHzero
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => ℂ × E
theorem seed_source_collision_actual_exact_split_fold (d s : B→ℂ)
    (hd : Function.Injective d) (rd : star d=d) (rs : star s=s) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ g : (ℂ × ℂ)→E, AnalyticAt ℂ g 0 ∧ g 0=(0,d i*d j,t₀,Pi.single i 1) ∧
      (∀ᶠ x in 𝓝 (0:ℂ × ℂ), seedCollisionPivotMap d (seedMoveCoordinate s i x.1)
        (seedComplexOff d (seedMoveCoordinate s i x.1)) i 1 (g x)=(t₀+x.2,0,0,0)) ∧
      (∀ᶠ x in 𝓝 (0:ℝ × ℝ), star (g (x.1,x.2))=g (x.1,x.2)) ∧
      (∀ᶠ a : ℂ in 𝓝 0,
        g (a,0)=(0,d i*d j,t₀,Pi.single i 1+Pi.single j (a/(t₀-s j))) ∧
        g (a,a)=(0,-(t₀+a)*d i-(d i)^2,t₀+a,Pi.single i 1)) ∧
      (∃ u : ℂ→ℂ, AnalyticAt ℂ u 0 ∧ u 0=((d j-d i)/(t₀-s j))^2 ∧
        ∀ᶠ v : ℂ in 𝓝 0, (g (0,v)).1=v^2*u v) := by
  dsimp only
  let t : ℂ := -(d i+d j)
  let z : ℂ := d i*d j
  let y : B→ℂ := Pi.single i 1
  let h : B→B→ℂ := seedComplexOff d s
  let f := seedCollisionPivotMap d s h i 1
  let p : E := (0,z,t,y)
  have fac (k : B) : z+t*d k+(d k)^2=(d k-d i)*(d k-d j) := by dsimp [z,t]; ring
  have top0 (k : B) : (z+t*d k+(d k)^2)*y k=0 := by
    rw [fac]
    by_cases ki : k=i <;> simp [ki,y,Pi.single_apply]
  have bot0 : (∑ k,(t-s k)*y k)=0 := by
    simpa [y,Pi.single_apply,mul_ite,Finset.sum_ite_eq',t] using (sub_eq_zero.mpr si.symm : t-s i=0)
  have p0 : f p=(t,0,0,0) := by
    simp [f,p,seedCollisionPivotMap,y,bot0,top0]
    rfl
  obtain ⟨D,dF,dEq⟩ := seedCollisionPivotMap_strict_derivative d s h i 1 z t y
  have di : Function.Injective D := by
    have dk : LinearMap.ker (D : E→ₗ[ℂ]E)=⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w e
      have e' := (dEq w).symm.trans e
      have τ : w.2.2.1=0 := congrArg Prod.fst e'
      have ηi : w.2.2.2 i=0 := congrArg (fun p : E=>p.2.1) e'
      have be : (∑ k,(t-s k)*w.2.2.2 k)=0 := by
        have H := congrArg (fun p : E=>p.2.2.1) e'
        change (∑ k,(t-s k)*w.2.2.2 k)+w.2.2.1*(∑ k,y k)=0 at H
        simpa [τ] using H
      have te (k : B) : ((d k-d i)*(d k-d j))*w.2.2.2 k+w.2.1*y k+w.1*h k i=0 := by
        have a := congrArg (fun p : E=>p.2.2.2 k) e'
        change (z+t*d k+(d k)^2)*w.2.2.2 k+(w.2.1+w.2.2.1*d k)*y k+
          w.1*(∑ p,h k p*y p)=0 at a
        rw [fac,τ,zero_mul,add_zero] at a
        simpa [y,Pi.single_apply,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq] using a
      have hn : h j i≠0 := by
        unfold h seedComplexOff
        rw [if_neg (Ne.symm ij)]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm sj)) (sub_ne_zero.mpr (fun e=>ij (hd e).symm))
      have hh : w.1=0 := by
        have hj := te j
        simp [y,Ne.symm ij,mul_eq_zero,hn] at hj
        exact hj
      have hz : w.2.1=0 := by simpa [y,hh,Pi.single_apply] using te i
      have out (k : B) (ki : k≠i) (kj : k≠j) : w.2.2.2 k=0 := by
        have nz (a : B) (ka : k≠a) : d k-d a≠0 := sub_ne_zero.mpr (fun e=>ka (hd e))
        have H := te k
        simp [hh,hz,mul_eq_zero,nz _ ki,nz _ kj] at H
        exact H
      rw [Finset.sum_eq_single j] at be
      · have wj := (mul_eq_zero.mp be).resolve_left (sub_ne_zero.mpr (fun a=>sj (a.symm.trans si.symm)))
        have η : w.2.2.2=0 := by
          funext k
          by_cases ki : k=i
          · simpa [ki] using ηi
          by_cases kj : k=j
          · simpa [kj] using wj
          exact out k ki kj
        exact Prod.ext hh (Prod.ext hz (Prod.ext τ η))
      · intro k _ kj
        by_cases ki : k=i
        · subst k
          simp [ηi]
        · simp [out k ki kj]
      · simp
    exact LinearMap.ker_eq_bot.mp dk
  have fC : AnalyticAt ℂ f p := by
    let hL : E→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ _
    let zL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)
    let tL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _))
    let yL (j : B) : E→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))
    have botA : AnalyticAt ℂ (fun w=>∑ k,(tL w-s k)*yL k w) p := by
      apply Finset.univ.analyticAt_sum
      intro k _
      exact ((tL.analyticAt p).sub analyticAt_const).mul ((yL k).analyticAt p)
    have topA (k : B) : AnalyticAt ℂ
        (fun w=>(zL w+tL w*d k+(d k)^2)*yL k w +hL w*(∑ j,h k j*yL j w)) p := by
      exact ((((zL.analyticAt p).add ((tL.analyticAt p).mul analyticAt_const)).add analyticAt_const).mul
        ((yL k).analyticAt p)).add ((hL.analyticAt p).mul
          (Finset.univ.analyticAt_sum (fun j _=>analyticAt_const.mul ((yL j).analyticAt p))))
    exact (tL.analyticAt p).prod (((yL i).analyticAt p).sub analyticAt_const |>.prod
      (botA.prod (analyticAt_pi_iff.mpr topA)))
  let F := seedTwoParameterChart d s i
  have F0 : F (0,p)=(0,t,0,0,0) := by
    change (0,f p+(0:ℂ)•seedMoveCorrection d i p)=_
    rw [zero_smul,add_zero,p0]
  obtain ⟨G,gc,g0,ge⟩ := seed_two_parameter_inverse_abstract d s i p D dF di fC
  have GC : AnalyticAt ℂ G (F (0,p)) := gc
  have G0 : G (F (0,p))=(0,p) := g0
  let j0 (x : ℂ × ℂ) : S := (x.1,t+x.2,0,0,0)
  let fl := ContinuousLinearMap.fst ℂ ℂ ℂ
  let sl := ContinuousLinearMap.snd ℂ ℂ ℂ
  have jc : AnalyticAt ℂ j0 0 :=
    (fl.analyticAt 0).prod ((analyticAt_const.add (sl.analyticAt 0)).prod analyticAt_const)
  have jz : j0 0=F (0,p) := by rw [F0]; simp [j0]
  let S0 := ContinuousLinearMap.snd ℂ ℂ E
  let g := S0 ∘ (G ∘ j0)
  have ga : AnalyticAt ℂ g 0 := by
    have H : AnalyticAt ℂ (G∘j0) 0 := (show AnalyticAt ℂ G (j0 0) by rw [jz]; exact GC).comp jc
    exact AnalyticAt.comp (f:=G∘j0) (g:=S0) (S0.analyticAt (G (j0 0))) H
  refine ⟨g,ga,?_,?_,?_,?_,?_⟩
  · change (G (j0 0)).2=p
    rw [jz,G0]
  · have jt : Tendsto j0 (𝓝 0) (𝓝 (F (0,p))) := by rw [←jz]; exact jc.continuousAt
    filter_upwards [jt.eventually ge] with x hx
    have hx' : F (G (j0 x))=j0 x := hx
    have A : (G (j0 x)).1=x.1 := congrArg Prod.fst hx'
    change seedTwoParameterChart d s i ((G (j0 x)).1,(G (j0 x)).2)=j0 x at hx'
    rw [A,seedTwoParameterChart_actual] at hx'
    exact congrArg Prod.snd hx'

  · obtain ⟨U,Up,inj⟩ := seed_two_parameter_chart_locally_inj d s i p D dF di fC
    have rd' (b : B) : star (d b)=d b := congrFun rd b
    have jfix : star ((0,p):S)=(0,p) := by
      simp only [p,z,t,y,Prod.star_def,star_zero,star_neg,star_add,star_mul',rd']
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
      funext k
      simp only [Pi.star_apply,Pi.single_apply]
      split_ifs <;> simp
    have gc0 : Tendsto G (𝓝 (F (0,p))) (𝓝 (0,p)) := by
      have e : Tendsto G (𝓝 (F (0,p))) (𝓝 (G (F (0,p)))) := GC.continuousAt
      rwa [G0] at e
    have Inv := seed_real_inverse_equivariance F star G (0,p) jfix continuous_star.continuousAt
      (seed_two_parameter_star_commutes d s i rd rs) U Up inj gc0 ge
    let rc (x : ℝ × ℝ) : ℂ × ℂ := (x.1,x.2)
    have rcC : Continuous rc := (Complex.ofRealCLM.continuous.comp continuous_fst).prodMk
      (Complex.ofRealCLM.continuous.comp continuous_snd)
    have t0 : Tendsto (j0∘rc) (𝓝 (0:ℝ × ℝ)) (𝓝 (F (0,p))) := by
      rw [←jz]
      have c0 : Tendsto rc (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℂ × ℂ)) := by
        have H : Tendsto rc (𝓝 (0:ℝ × ℝ)) (𝓝 (rc 0)) := rcC.continuousAt
        simpa [rc] using H
      exact (show Tendsto j0 (𝓝 (0:ℂ × ℂ)) (𝓝 (j0 0)) from jc.continuousAt).comp c0
    filter_upwards [t0.eventually Inv] with x e
    have fix : star (j0 (rc x))=j0 (rc x) := by
      simp [j0,rc,Prod.star_def,t,rd']
    exact congrArg Prod.snd (e fix)

  · obtain ⟨U,Up,inj⟩ := seed_two_parameter_chart_locally_inj d s i p D dF di fC
    let A (a : ℂ) := seedMoveCoordinate s i a
    let W (a : ℂ) : S := (a,0,z,t,Pi.single i 1+Pi.single j (-(t-A a i)/(t-A a j)))
    let V (a : ℂ) : S := (a,0,-(t+a)*d i-(d i)^2,t+a,Pi.single i 1)
    have Ai (a : ℂ) : A a i=t+a := by simp [A,seedMoveCoordinate,si,t]
    have Aj (a : ℂ) : A a j=s j := by simp [A,seedMoveCoordinate,Ne.symm ij]
    have nj : t-s j≠0 := sub_ne_zero.mpr (fun e=>sj (e.symm.trans si.symm))
    have vz : V 0=(0,p) := by
      have H : -t*d i-(d i)^2=z := by dsimp [t,z]; ring
      simp [V,p,y,←neg_mul,H]
    have wz : W 0=(0,p) := by simp [W,p,y,Ai,Pi.single_zero]
    have vC : Continuous V := by
      unfold V
      fun_prop
    have wC : Continuous W := by
      have hw : W=fun a : ℂ => (a,0,z,t,Pi.single i 1+Pi.single j (-(t-(t+a))/(t-s j))) := by
        funext a
        simp only [W,Ai,Aj]
      rw [hw]
      have hs : Continuous (fun a : ℂ => Pi.single j (-(t-(t+a))/(t-s j)) : ℂ→B→ℂ) := by
        apply continuous_pi; intro k
        by_cases hk : k=j
        · subst k; simp only [Pi.single_eq_same]; fun_prop
        · simpa only [Pi.single_eq_of_ne hk] using (continuous_const : Continuous (fun _ : ℂ => (0:ℂ)))
      exact continuous_id.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk (continuous_const.add hs))))
    have Vout (a : ℂ) : F (V a)=j0 (a,a) := by
      rw [show V a=(a,((0,-A a i*d i-(d i)^2,A a i,Pi.single i 1):E)) by simp only [V,Ai]]
      rw [show F (a,((0,-A a i*d i-(d i)^2,A a i,Pi.single i 1):E))=
          seedTwoParameterChart d s i (a,((0,-A a i*d i-(d i)^2,A a i,Pi.single i 1):E)) by rfl,
        seedTwoParameterChart_actual,seed_complex_hzero_singleton]
      rw [show seedMoveCoordinate s i a i=t+a from Ai a]
    have Wout (a : ℂ) : F (W a)=j0 (a,0) := by
      change seedTwoParameterChart d s i (a,((0,z,t,Pi.single i 1+
        Pi.single j (-(t-A a i)/(t-A a j))):E))=_
      rw [seedTwoParameterChart_actual]
      have nj' : -(d i+d j)-A a j≠0 := by rw [Aj]; exact nj
      rw [show seedMoveCoordinate s i a=A a by rfl]
      rw [show seedCollisionPivotMap d (A a) (seedComplexOff d (A a)) i 1
        ((0,z,t,Pi.single i 1+Pi.single j (-(t-A a i)/(t-A a j))):E)=(t,0,0,0)
        from seed_complex_hzero_pair d (A a) i j ij nj']
      simp [j0]
    have eRoot (q : ℂ→ℂ × ℂ) (qc : Continuous q) (qz : q 0=0)
        (Z : ℂ→S) (Zc : Continuous Z) (Zz : Z 0=(0,p)) (Zo : ∀ a, F (Z a)=j0 (q a)) :
        ∀ᶠ a : ℂ in 𝓝 0, G (j0 (q a))=Z a := by
      have J : Tendsto (j0∘q) (𝓝 (0:ℂ)) (𝓝 (F (0,p))) := by
        rw [←jz]
        have Q : Tendsto q (𝓝 (0:ℂ)) (𝓝 (q 0)) := qc.continuousAt
        rw [qz] at Q
        exact (show Tendsto j0 (𝓝 (0:ℂ × ℂ)) (𝓝 (j0 0)) from jc.continuousAt).comp Q
      have Cg : Tendsto G (𝓝 (F (0,p))) (𝓝 (0,p)) := by
        have H : Tendsto G (𝓝 (F (0,p))) (𝓝 (G (F (0,p)))) := GC.continuousAt
        rwa [G0] at H
      have Cz : Tendsto Z (𝓝 (0:ℂ)) (𝓝 (0,p)) := by
        rw [←Zz]; exact Zc.continuousAt
      filter_upwards [(Cg.comp J).eventually Up,Cz.eventually Up,J.eventually ge] with a u v e
      exact inj u v (e.trans (Zo a).symm)
    have eW := eRoot (fun a : ℂ => (a,0)) (continuous_id.prodMk continuous_const) rfl W wC wz Wout
    have eV := eRoot (fun a : ℂ => (a,a)) (continuous_id.prodMk continuous_id) rfl V vC vz Vout
    filter_upwards [eW,eV] with a aw av
    have aw' : g (a,0)=(W a).2 := congrArg Prod.snd aw
    have av' : g (a,a)=(V a).2 := congrArg Prod.snd av
    have w' : (W a).2=(0,z,t,Pi.single i 1+Pi.single j (a/(t-s j))) := by
      simp only [W,Ai,Aj,Prod.snd]
      rw [show -(t-(t+a))=a by ring]
    exact ⟨aw'.trans w',av'⟩

  · obtain ⟨U,Up,inj⟩ := seed_two_parameter_chart_locally_inj d s i p D dF di fC
    obtain ⟨G₁,GC₁,GZ₁,GE₁,u,au,uz,eq⟩ := seed_source_collision_actual_fold d s hd i j ij si sj
    refine ⟨u,au,uz,?_⟩
    let q (v : ℂ) : ℂ × ℂ := (0,v)
    have Q : Tendsto q (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id : Continuous q).continuousAt
    have J : Tendsto (j0∘q) (𝓝 (0:ℂ)) (𝓝 (F (0,p))) := by
      rw [←jz]
      exact (show Tendsto j0 (𝓝 (0:ℂ × ℂ)) (𝓝 (j0 0)) from jc.continuousAt).comp Q
    have Cg : Tendsto G (𝓝 (F (0,p))) (𝓝 (0,p)) := by
      have H : Tendsto G (𝓝 (F (0,p))) (𝓝 (G (F (0,p)))) := GC.continuousAt
      rwa [G0] at H
    have C₁ : Tendsto (fun v : ℂ => ((0,G₁ v):S)) (𝓝 0) (𝓝 (0,p)) := by
      have H : Tendsto G₁ (𝓝 0) (𝓝 p) := by rw [←show G₁ 0=p from GZ₁]; exact GC₁.continuousAt
      exact tendsto_const_nhds.prodMk_nhds H
    filter_upwards [(Cg.comp J).eventually Up,C₁.eventually Up,J.eventually ge,GE₁,eq]
      with v cv cv₁ e e₁ ev
    have match₁ : F ((0,G₁ v):S)=j0 (q v) := by
      change (0,(f (G₁ v)+(0:ℂ)•seedMoveCorrection d i (G₁ v)))=_
      rw [zero_smul,add_zero]
      exact Prod.ext rfl e₁
    exact (congrArg (fun x : S => x.2.1) (inj cv cv₁ (e.trans match₁.symm))).trans ev
#print axioms seed_source_collision_actual_exact_split_fold
end
end LeanSuite.PPTSlot
