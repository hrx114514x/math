import Suite.PPTV24GrowingSeedTwoParameterChart
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => ℂ × E
theorem seed_source_collision_actual_two_parameter_curve (d s : B→ℂ)
    (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ g : (ℂ × ℂ)→E, AnalyticAt ℂ g 0 ∧ g 0=(0,d i*d j,t₀,Pi.single i 1) ∧
      ∀ᶠ x in 𝓝 (0:ℂ × ℂ), seedCollisionPivotMap d (seedMoveCoordinate s i x.1)
        (seedComplexOff d (seedMoveCoordinate s i x.1)) i 1 (g x)=(t₀+x.2,0,0,0) := by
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
  refine ⟨g,ga,?_,?_⟩
  · change (G (j0 0)).2=p
    rw [jz,G0]
  · have jt : Tendsto j0 (𝓝 0) (𝓝 (F (0,p))) := by rw [←jz]; exact jc.continuousAt
    filter_upwards [jt.eventually ge] with x hx
    have hx' : F (G (j0 x))=j0 x := hx
    have A : (G (j0 x)).1=x.1 := congrArg Prod.fst hx'
    change seedTwoParameterChart d s i ((G (j0 x)).1,(G (j0 x)).2)=j0 x at hx'
    rw [A,seedTwoParameterChart_actual] at hx'
    exact congrArg Prod.snd hx'

#print axioms seed_source_collision_actual_two_parameter_curve
end
end LeanSuite.PPTSlot
