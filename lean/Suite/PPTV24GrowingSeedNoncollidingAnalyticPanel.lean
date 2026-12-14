import Suite.PPTV24GrowingSeedNoncollidingFullHolomorphic
import Suite.PPTV24GrowingSeedHzeroLocalLift
import Suite.PPTV24GrowingSeedScalarPairGerm
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_collision_move_eq_hzero_move (d : B→ℝ) (i j : B) (a : ℂ) :
    seedMoveCoordinate (seedCollisionRealRates d i j) i a=
      seedHzeroMove d i (-((d i:ℂ)+d j)+a) := by
  funext k
  by_cases e : k=i
  · subst k
    simp [seedMoveCoordinate,seedCollisionRealRates,seedHzeroMove]
  · simp [seedMoveCoordinate,seedCollisionRealRates,seedHzeroMove,Function.update_of_ne e,e]

theorem seed_actual_noncolliding_analytic_panel
    (d : B→ℝ) (dp : ∀ b,0<d b) (hd : Function.Injective d) (i j : B)
    (Q : Sym2 B) (Q1 : Q≠Sym2.mk (i,i)) (Q2 : Q≠Sym2.mk (i,j)) :
    let D : B→ℂ := fun b=>d b
    let q := seedCollisionRealRates d i j
    let k := seedSymInf Q
    let t := -((d i:ℂ)+d j)
    ∃ G : P→E,
      (∀ᶠ x in 𝓝 (q,0), AnalyticAt ℂ G x ∧
        seedFullParameterChart D k (x.1,G x)=(x.2,0,0,0) ∧
        seedHRegularAt D k x.1 (G x)) ∧
      (∀ᶠ a : ℂ in 𝓝 0,
        G (seedMoveCoordinate q i a,0)=seedHzeroLabeledLift d i Q (t+a)) := by
  dsimp only
  let D : B→ℂ := fun b=>d b
  let q := seedCollisionRealRates d i j
  let k := seedSymInf Q
  let l := seedSymSup Q
  let t := -((d i:ℂ)+d j)
  let p := seedHzeroLabeledLift d i Q t
  obtain ⟨G,ga,g0,gr,gl⟩ := seed_actual_noncolliding_full_holomorphic_lift d dp hd i j Q Q1 Q2
  refine ⟨G,?_,?_⟩
  · obtain ⟨U,US,UO,UM⟩ := mem_nhds_iff.mp gr
    obtain ⟨V,VS,VO,VM⟩ := mem_nhds_iff.mp gl
    let w (x : P) := (x.1,G x)
    have wC : ContinuousAt w (q,0) := continuous_fst.continuousAt.prodMk ga.continuousAt
    have w0 : w (q,0)=(q,p) := Prod.ext rfl g0
    have wT : Tendsto w (𝓝 (q,0)) (𝓝 (q,p)) := by rw [←w0]; exact wC
    filter_upwards [ga.eventually_analyticAt,UO.mem_nhds UM,wT.eventually (VO.mem_nhds VM)] with x a u v
    have rx : seedFullParameterChart D k (x.1,G x)=(x.2,0,0,0) := US u
    have ex : (G x).1=x.2 := congrArg Prod.fst rx
    refine ⟨a,rx,G,?_,?_,?_,?_⟩
    · rwa [ex]
    · rw [ex,Prod.eta]
    · rw [ex,Prod.eta]
      exact (show ∀ᶠ z in 𝓝 x,z∈U from UO.mem_nhds u).mono (fun z hz => @US z hz)
    · exact (show ∀ᶠ z in 𝓝 (x.1,G x),z∈V from VO.mem_nhds v).mono (fun z hz => @VS z hz)
  · have pQ : Sym2.mk (k,l)=Q := seedSym_sorted_eq Q
    have safe0 (ne : k≠l) : -((d k:ℂ)+d l)≠seedHzeroMove d i t l := by
      have other : ¬((k=i ∧ l=j)∨(k=j ∧ l=i)) := by
        intro h
        apply Q2
        rw [←pQ]
        rcases h with h|h
        · rw [h.1,h.2]
        · rw [h.1,h.2]; exact Sym2.eq_swap
      exact (seed_collision_other_pairs d dp hd i j k l ne other).2
    let wl (a : ℂ) := seedHzeroMove d i (t+a)
    have wC : Continuous wl := by
      apply continuous_pi
      intro b
      by_cases e : b=i
      · subst b; simp only [wl,seedHzeroMove,Function.update_self]
        exact continuous_const.add continuous_id
      · simp only [wl,seedHzeroMove,Function.update_of_ne e]
        exact continuous_const
    have w0 : wl 0=q := by simp only [wl,add_zero]; rfl
    have L0 : AnalyticAt ℂ (seedHzeroLabeledLift d i Q) t :=
      (seed_hzero_labeled_lift_given_pair_denominator d i Q t safe0).1
    let j (a : ℂ) := (wl a,seedHzeroLabeledLift d i Q (t+a))
    have saC : ContinuousAt (fun a : ℂ=>t+a) (0:ℂ) :=
      (continuous_const.add continuous_id).continuousAt
    have sc : ContinuousAt (seedHzeroLabeledLift d i Q) (t+(0:ℂ)) := by rw [add_zero]; exact L0.continuousAt
    have Cc : ContinuousAt (fun a : ℂ=>seedHzeroLabeledLift d i Q (t+a)) 0 :=
      ContinuousAt.comp (f:=fun a : ℂ=>t+a) (g:=seedHzeroLabeledLift d i Q) sc saC
    have jc : ContinuousAt j (0:ℂ) := wC.continuousAt.prodMk Cc
    have j0 : j 0=(q,p) := Prod.ext w0 (by change seedHzeroLabeledLift d i Q (t+0)=p; rw [add_zero])
    have jt : Tendsto j (𝓝 (0:ℂ)) (𝓝 (q,p)) := by rw [←j0]; exact jc
    have le : ∀ᶠ a : ℂ in 𝓝 0,
        k≠l → -((d k:ℂ)+d l)≠seedHzeroMove d i (t+a) l := by
      by_cases e : k=l
      · exact Filter.Eventually.of_forall (fun _ q=>False.elim (q e))
      · have pC : ContinuousAt (fun a => wl a l) (0:ℂ) :=
          (continuous_apply l).continuousAt.comp wC.continuousAt
        have T : wl 0 l≠-((d k:ℂ)+d l) := by
          simpa only [wl,add_zero] using (safe0 e).symm
        exact (pC.eventually_ne T).mono (fun _ h _=>h.symm)
    filter_upwards [jt.eventually gl,le] with a ha sa
    let Y := seedHzeroLabeledLift d i Q (t+a)
    have er := seed_hzero_labeled_lift_given_pair_denominator d i Q (t+a) sa
    have e : (seedCollisionPivotMap D (wl a) (seedComplexOff D (wl a)) k 1 Y).2=0 := congrArg Prod.snd er.2.2
    have eq : seedFullParameterChart D k (j a)=((j a).2.1,0,0,0) := Prod.ext rfl e
    have z := ha eq
    change G (wl a,Y.1)=Y at z
    rw [er.2.1] at z
    rw [seed_collision_move_eq_hzero_move]
    exact z

#print axioms seed_collision_move_eq_hzero_move
#print axioms seed_actual_noncolliding_analytic_panel
end
end LeanSuite.PPTSlot
