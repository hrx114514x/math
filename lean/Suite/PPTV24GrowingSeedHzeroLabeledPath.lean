import Suite.PPTV24GrowingSeedHzeroAvoiding
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

def seedHzeroLabeledLift (d : B→ℝ) (i : B) (p : Sym2 B) (w : ℂ) : E :=
  let k := seedSymInf p
  let l := seedSymSup p
  let q := seedHzeroMove d i w
  if k=l then (0,-q k*(d k)-(d k:ℂ)^2,q k,Pi.single k 1)
  else
    let t : ℂ := -((d k:ℂ)+d l)
    (0,(d k:ℂ)*d l,t,Pi.single k 1+Pi.single l (-(t-q k)/(t-q l)))

theorem seed_hzero_labeled_lift_regular (d : B→ℝ) (dp : ∀ k,0<d k)
    (i : B) (p : Sym2 B) (w : ℂ) (ok : w∉seedHzeroBadSet d i) :
    let k := seedSymInf p
    let q := seedHzeroMove d i w
    let D : B→ℂ := fun b=>d b
    let x := seedHzeroLabeledLift d i p w
    AnalyticAt ℂ (seedHzeroLabeledLift d i p) w ∧ x.1=0 ∧
      seedCollisionPivotMap D q (seedComplexOff D q) k 1 x=(x.2.2.1,0,0,0) := by
  dsimp only
  let k := seedSymInf p
  let l := seedSymSup p
  let q (w : ℂ) := seedHzeroMove d i w
  let D : B→ℂ := fun b=>d b
  let t : ℂ := -((d k:ℂ)+d l)
  have qa (b : B) : AnalyticAt ℂ (fun w=>q w b) w := by
    by_cases bq : b=i
    · subst b; simpa [q,seedHzeroMove] using analyticAt_id
    · simpa [q,seedHzeroMove,Function.update_of_ne bq] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ=>(d b:ℂ)) w)
  by_cases kl : k=l
  · have E₀ : seedHzeroLabeledLift d i p=(fun w : ℂ=>
         ((0,-q w k*(d k)-(d k:ℂ)^2,q w k,Pi.single k 1):E)) := by
      funext a; simp [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,q]
    rw [E₀]
    have za := ((qa k).neg.mul (analyticAt_const (v:=(d k:ℂ)))).sub
      (analyticAt_const (v:=((d k:ℂ)^2)))
    exact ⟨analyticAt_const.prod (za.prod ((qa k).prod analyticAt_const)),rfl,
      seed_complex_hzero_singleton D (q w) k⟩
  · have E₀ : seedHzeroLabeledLift d i p=(fun w : ℂ=>
          ((0,(d k:ℂ)*d l,t,Pi.single k 1+Pi.single l (-(t-q w k)/(t-q w l))):E)) := by
      funext a; simp [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,t,q]
    rw [E₀]
    have tj : t-q w l≠0 := sub_ne_zero.mpr (seed_hzero_moving_pair_simple d dp i w ok k l kl).2
    have wa : AnalyticAt ℂ (fun v=>-(t-q v k)/(t-q v l)) w :=
      (analyticAt_const.sub (qa k)).neg.div (analyticAt_const.sub (qa l)) tj
    have ya : AnalyticAt ℂ (fun v=>Pi.single k 1+Pi.single l (-(t-q v k)/(t-q v l)):ℂ→B→ℂ) w := by
      apply analyticAt_pi_iff.mpr
      intro n
      by_cases nL : n=l
      · subst n; simpa [Pi.add_apply,Pi.single_eq_same] using
          ((analyticAt_const (v:=(Pi.single k (1:ℂ):B→ℂ) l)).add wa)
      · simp only [Pi.add_apply,Pi.single_eq_of_ne nL,add_zero]
        exact analyticAt_const
    exact ⟨analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod ya)),rfl,
      seed_complex_hzero_pair D (q w) k l kl tj⟩

theorem seed_hzero_labeled_path (d : B→ℝ) (dp : ∀ k,0<d k)
    (i : B) (w : ℝ) (ok : (w:ℂ)∉seedHzeroBadSet d i) :
    ∃ γ : Path (d i:ℂ) (w:ℂ),
      (∀ t, γ t∉seedHzeroBadSet d i) ∧
      ∀ p : Sym2 B, Continuous (fun t=>seedHzeroLabeledLift d i p (γ t)) := by
  obtain ⟨γ,mem⟩ := seed_hzero_moving_endpoint_path d dp i w ok
  refine ⟨γ,mem,?_⟩
  intro p
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (seed_hzero_labeled_lift_regular d dp i p (γ t) (mem t)).1.continuousAt.comp γ.continuous.continuousAt

#print axioms seed_hzero_labeled_lift_regular
#print axioms seed_hzero_labeled_path
end
end LeanSuite.PPTSlot
