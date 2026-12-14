import Suite.PPTV24GrowingSeedCollisionDerivative
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

def seedComplexOff (d s : B→ℂ) (i j : B) : ℂ :=
  if i=j then 0 else (s j-s i)/(d i-d j)

theorem seed_source_collision_actual_local_curve (d s : B→ℂ)
    (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ g : ℂ→E, ContinuousAt g 0 ∧ g 0=(0,d i*d j,t₀,Pi.single i 1) ∧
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
  obtain ⟨G,gc,g0,ge⟩ := quantitative_complex_local_inverse_injective f p D dF di
  let j0 : ℂ→E := fun v=>(t+v,0,0,0)
  have jc : ContinuousAt j0 0 := by unfold j0; fun_prop
  have jz : j0 0=f p := by rw [p0]; simp [j0]
  refine ⟨G∘j0,?_,?_,?_⟩
  · exact (show ContinuousAt G (j0 0) by rw [jz]; exact gc).comp jc
  · change G (j0 0)=p
    rw [jz]
    exact g0
  · have jt : Tendsto j0 (𝓝 0) (𝓝 (f p)) := by rw [←jz]; exact jc
    exact jt.eventually ge

#print axioms seed_source_collision_actual_local_curve
end
end LeanSuite.PPTSlot
