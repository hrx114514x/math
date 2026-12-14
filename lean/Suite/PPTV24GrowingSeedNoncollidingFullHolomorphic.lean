import Suite.PPTV24GrowingSeedHzeroGeneralHolomorphicLift
import Suite.PPTV24GrowingSeedExchangeOtherLabels
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_actual_noncolliding_full_holomorphic_lift
    (d : B→ℝ) (dp : ∀ b,0<d b) (hd : Function.Injective d)
    (i j : B) (Q : Sym2 B) (Q1 : Q≠Sym2.mk (i,i)) (Q2 : Q≠Sym2.mk (i,j)) :
    let D : B→ℂ := fun b=>d b
    let q := seedCollisionRealRates d i j
    let k := seedSymInf Q
    let p := seedHzeroLabeledLift d i Q (-((d i:ℂ)+d j))
    ∃ G : P→E, AnalyticAt ℂ G (q,0) ∧ G (q,0)=p ∧
      (∀ᶠ x in 𝓝 (q,0), seedFullParameterChart D k (x.1,G x)=(x.2,0,0,0)) ∧
      (∀ᶠ r in 𝓝 (q,p), seedFullParameterChart D k r=(r.2.1,0,0,0) →
        G (r.1,r.2.1)=r.2) := by
  dsimp only
  let D : B→ℂ := fun b=>d b
  let q := seedCollisionRealRates d i j
  let k := seedSymInf Q
  let l := seedSymSup Q
  let p := seedHzeroLabeledLift d i Q (-((d i:ℂ)+d j))
  have dI : Function.Injective D := fun _ _ e=>hd (Complex.ofReal_injective e)
  have qeq : seedHzeroMove d i (-((d i:ℂ)+d j))=q := rfl
  have klQ : Sym2.mk (k,l)=Q := seedSym_sorted_eq Q
  by_cases kl : k=l
  · have ki : k≠i := by
      intro e
      exact Q1 (by rw [←klQ,←kl,e])
    have exc (b : B) (bk : b≠k) : q k≠-(D k+D b) :=
      seed_collision_other_singletons d dp hd i j k b bk.symm (fun e=>ki e.1)
    have pEq : p=(0,-q k*D k-(D k)^2,q k,Pi.single k 1) := by
      simp only [p,seedHzeroLabeledLift,←show k=seedSymInf Q by rfl,
        ←show l=seedSymSup Q by rfl,kl,if_true,qeq,D]
    have H := seed_hzero_general_full_holomorphic_lift D q k (-q k*D k-(D k)^2)
      (q k) (Pi.single k 1) (seed_complex_hzero_singleton D q k)
      (fun ξ τ η e tp bt=>seed_hzero_singleton_simple_general_s D q dI k exc ξ τ η e tp bt)
    rw [show seedHzeroLabeledLift d i Q (-((d i:ℂ)+d j))=p by rfl,pEq]
    exact H
  · have not : ¬((k=i ∧ l=j)∨(k=j ∧ l=i)) := by
      intro h
      apply Q2
      rw [←klQ]
      rcases h with h|h
      · rw [h.1,h.2]
      · rw [h.1,h.2]; exact Sym2.eq_swap
    obtain ⟨ti,tj⟩ := seed_collision_other_pairs d dp hd i j k l kl not
    let t := -(D k+D l)
    let y : B→ℂ := Pi.single k 1+Pi.single l (-(t-q k)/(t-q l))
    have pEq : p=(0,D k*D l,t,y) := by
      simp only [p,seedHzeroLabeledLift,←show k=seedSymInf Q by rfl,
        ←show l=seedSymSup Q by rfl,kl,if_false,qeq,D,t,y]
    have H := seed_hzero_general_full_holomorphic_lift D q k (D k*D l) t y
      (seed_complex_hzero_pair D q k l kl (sub_ne_zero.mpr tj))
      (fun ξ τ η e=>seed_hzero_pair_simple_general_s D q dI k l kl ti tj ξ τ η e)
    rw [show seedHzeroLabeledLift d i Q (-((d i:ℂ)+d j))=p by rfl,pEq]
    exact H

#print axioms seed_actual_noncolliding_full_holomorphic_lift
end
end LeanSuite.PPTSlot
