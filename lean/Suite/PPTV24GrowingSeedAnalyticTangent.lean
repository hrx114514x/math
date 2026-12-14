import Suite.PPTV24GrowingSeedCollisionCurve
import Suite.PPTV24GrowingSeedAnalyticInverse
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_source_collision_analytic_tangent (d s : B→ℂ)
    (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧
      HasStrictDerivAt g ((0,-d i,1,(Pi.single j (-(t₀-s j)⁻¹) : B→ℂ)) : E) 0 ∧ g 0=(0,d i*d j,t₀,Pi.single i 1) ∧
      ∀ᶠ v in 𝓝 (0:ℂ), seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g v)=(t₀+v,0,0,0) := by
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
  obtain ⟨S,eS,G,gc,gd,g0,ge⟩ := seed_complex_local_inverse_smooth f p D dF di fC
  let j0 : ℂ→E := fun v=>(t+v,0,0,0)
  have jc : AnalyticAt ℂ j0 0 := by unfold j0; fun_prop
  have jz : j0 0=f p := by rw [p0]; simp [j0]
  let q : E := (0,-d i,1,Pi.single j (-(t-s j)⁻¹))
  have Sd : S q=(1,0,0,0) := by
    change (S:E→L[ℂ]E) q=_
    rw [eS,dEq]
    have h0 : t-s j≠0 := sub_ne_zero.mpr (fun eq=>sj (eq.symm.trans si.symm))
    have diag (k : B) : (z+t*d k+(d k)^2)*(Pi.single j (-(t-s j)⁻¹):B→ℂ) k+
        ((-d i)+1*d k)*y k=0 := by
      rw [fac]
      by_cases ki : k=i <;> by_cases kj : k=j <;>
        simp [y,ki,kj,ij,Ne.symm ij,Pi.single_apply]
    have qbot : (∑ k,(t-s k)*(Pi.single j (-(t-s j)⁻¹):B→ℂ) k)+1*(∑ k,y k)=0 := by
      simp [y,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_ite,h0,mul_neg]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [q,Pi.single_apply,ij]
    · exact qbot
    · funext k
      simpa only [q,zero_mul,add_zero,Pi.zero_apply] using diag k
  have Sd' : S.symm (1,0,0,0)=q := by rw [←Sd,S.symm_apply_apply]
  have jd : HasStrictDerivAt j0 ((1,0,0,0):E) 0 := by
    let L : ℂ→L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).prod (0:ℂ→L[ℂ](ℂ × ℂ × (B→ℂ)))
    have ee := (L.hasStrictFDerivAt (x:=(0:ℂ))).const_add ((t,0,0,0):E)
    have je : (fun x : ℂ => ((t,0,0,0):E)+L x)=j0 := by funext h; simp [L,j0]
    rw [je] at ee
    exact ee.hasStrictDerivAt
  have gg : HasStrictDerivAt (G∘j0) q 0 := by
    rw [←Sd']
    exact (show HasStrictFDerivAt G (S.symm:E→L[ℂ]E) (j0 0) by rw [jz]; exact gd).comp_hasStrictDerivAt 0 jd
  refine ⟨G∘j0,?_,gg,?_,?_⟩
  · exact (show AnalyticAt ℂ G (j0 0) by rw [jz]; exact gc).comp jc
  · change G (j0 0)=p
    rw [jz]
    exact g0
  · have jt : Tendsto j0 (𝓝 0) (𝓝 (f p)) := by rw [←jz]; exact jc.continuousAt
    exact jt.eventually ge

#print axioms seed_source_collision_analytic_tangent
end
end LeanSuite.PPTSlot
