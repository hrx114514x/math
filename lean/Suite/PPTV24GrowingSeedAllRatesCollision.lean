import Suite.PPTV24GrowingSeedFullParameterChart
import Suite.PPTV24GrowingSeedParametricAnalyticInverse
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

def seedFullCollisionChart (d : B→ℂ) (i : B) (x : (B→ℂ) × E) : E :=
  seedCollisionPivotMap d x.1 (seedComplexOff d x.1) i 1 x.2

theorem seed_full_collision_chart_analytic (d : B→ℂ) (i : B) (x : (B→ℂ) × E) :
    AnalyticAt ℂ (seedFullCollisionChart d i) x := by
  let p := ContinuousLinearMap.snd ℂ (B→ℂ) E
  let u := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let v := ContinuousLinearMap.snd ℂ ℂ (ℂ × (B→ℂ))
  let t := (ContinuousLinearMap.fst ℂ ℂ (B→ℂ)).comp (v.comp (u.comp p))
  have A := seed_full_parameter_chart_analytic d i x
  have C : AnalyticAt ℂ (u ∘ seedFullParameterChart d i) x :=
    AnalyticAt.comp (f:=seedFullParameterChart d i) (g:=u) (u.analyticAt _) A
  exact (t.analyticAt x).prod C

theorem seed_source_collision_all_rates_local_t_chart (d s : B→ℂ)
    (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    let p : E := (0,d i*d j,t₀,Pi.single i 1)
    ∃ G : P→E, AnalyticAt ℂ G (s,t₀) ∧ G (s,t₀)=p ∧
      (∀ᶠ x in 𝓝 (s,t₀), seedFullCollisionChart d i (x.1,G x)=(x.2,0,0,0)) ∧
      (∀ᶠ r in 𝓝 (s,p), seedFullCollisionChart d i r=(r.2.2.2.1,0,0,0) →
        G (r.1,r.2.2.2.1)=r.2) := by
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
  let F := seedFullCollisionChart d i
  obtain ⟨J,jA,j0,jR,jL⟩ := seed_full_parameter_analytic_inverse F s p
    (seed_full_collision_chart_analytic d i (s,p)) D dF di
  let k (x : P) : (B→ℂ) × E := (x.1,x.2,0,0,0)
  have kA : AnalyticAt ℂ k (s,t) :=
    ((ContinuousLinearMap.fst ℂ (B→ℂ) ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ (B→ℂ) ℂ).analyticAt _).prod analyticAt_const)
  have k0 : k (s,t)=(s,F (s,p)) := Prod.ext rfl p0.symm
  refine ⟨J∘k,(show AnalyticAt ℂ J (k (s,t)) by rw [k0]; exact jA).comp kA,?_,?_,?_⟩
  · change J (k (s,t))=p
    rwa [k0]
  · have T : Tendsto k (𝓝 (s,t)) (𝓝 (s,F (s,p))) := by rw [←k0]; exact kA.continuousAt
    exact T.eventually jR
  · filter_upwards [jL] with r e er
    change J (k (r.1,r.2.2.2.1))=r.2
    change F r=(r.2.2.2.1,0,0,0) at er
    rw [show k (r.1,r.2.2.2.1)=(r.1,F r) by rw [er]]
    exact e

#print axioms seed_full_collision_chart_analytic
#print axioms seed_source_collision_all_rates_local_t_chart
end
end LeanSuite.PPTSlot
