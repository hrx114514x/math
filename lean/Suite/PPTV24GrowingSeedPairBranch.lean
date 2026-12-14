import Suite.PPTV24GrowingSeedSourceBranches
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℝ×ℝ×ℝ×(B→ℝ)

theorem seed_source_pair_branch (d : B→ℝ) (dp : ∀ j,0<d j)
    (hd : Function.Injective d) (i j : B) (ij : i≠j) :
    let t : ℝ := -(d i+d j)
    let y : B→ℝ := Pi.single i (t-d j)+Pi.single j (-(t-d i))
    ∃ g : ℝ→E, ContinuousAt g 0 ∧ g 0=(0,d i*d j,t,y) ∧
      ∀ᶠ h in 𝓝 (0:ℝ),
        (g h).2.2.2 i=t-d j ∧
        growingSeedGram d (growingSeedQ d d h) h d *ᵥ
          prodVec (growingSeedChart (g h).2.1 (g h).2.2.1) (fun j=>(g h).2.2.2 j)=0 := by
  dsimp only
  let t : ℝ := -(d i+d j)
  let y : B→ℝ := Pi.single i (t-d j)+Pi.single j (-(t-d i))
  let tC : ℂ := -((d i:ℂ)+(d j:ℂ))
  let yC : B→ℂ := Pi.single i (tC-(d j:ℂ))+Pi.single j (-(tC-(d i:ℂ)))
  have tt : (t:ℂ)=tC := by simp [t,tC]
  have yy (k : B) : (y k:ℂ)=yC k := by
    by_cases ki : k=i <;> by_cases kj : k=j <;> simp [Pi.single_apply,y,yC,ki,kj,tt,ij,Ne.symm ij]
  have yn : y i=t-d j := by simp [y,Pi.single_apply,ij]
  have base := hzero_chart_pair d i j ij
  have top (k : B) : (d i*d j+t*d k+(d k)^2)*y k=0 := by
    have e := base.1 k
    rw [hzero_seedQ_multiplication,←add_mul] at e
    change ((d i:ℂ)*d j+tC*d k+(d k:ℂ)^2)*yC k=0 at e
    rw [←tt,←yy] at e
    exact_mod_cast e
  have bot : (∑ k,(t-d k)*y k)=0 := by
    have e := base.2
    change (∑ k,(tC-(d k:ℂ))*yC k)=0 at e
    simp_rw [←tt,←yy] at e
    exact_mod_cast e
  have inj (ξ τ : ℝ) (η : B→ℝ) (ei : η i=0)
      (bot : (∑ k,(t-d k)*η k)+τ*(∑ k,y k)=0)
      (top' : ∀ k, (d i*d j+t*d k+(d k)^2)*η k+(ξ+τ*d k)*y k=0) :
      ξ=0 ∧ τ=0 ∧ η=0 := by
    have tc (k : B) : growingSeed_linearTop (fun j=>(d j:ℂ)) ((d i:ℂ)*d j) tC
        yC ξ τ (fun j=>(η j:ℂ)) k=0 := by
      unfold growingSeed_linearTop
      rw [←tt,←yy]
      change ((d i:ℂ)*d j+(t:ℂ)*d k+(d k:ℂ)^2)*(η k:ℂ)+((ξ:ℂ)+(τ:ℂ)*d k)*(y k:ℂ)=0
      exact_mod_cast top' k
    have bc : growingSeed_linearBottom (fun j=>(d j:ℂ)) tC yC τ
        (fun j=>(η j:ℂ))=0 := by
      unfold growingSeed_linearBottom
      simp_rw [←tt,←yy]
      exact_mod_cast bot
    have ec : (η i:ℂ)=0 := by exact_mod_cast ei
    obtain ⟨a,b,c⟩ := growingSeed_pair_linear_injective d dp hd i j ij ξ τ
      (fun j=>(η j:ℂ)) ec tc bc
    refine ⟨by exact_mod_cast a,by exact_mod_cast b,?_⟩
    funext k
    have x := congrFun c k
    have x' : (η k:ℂ)=0 := x
    exact_mod_cast x'
  obtain ⟨g,gc,g0,ge⟩ := seedChartReal_continuation d d (seedSourceOff d d) i (t-d j)
    (d i*d j) t y yn bot top inj
  refine ⟨g,gc,g0,?_⟩
  filter_upwards [ge] with h hh
  refine ⟨?_,seedSource_realChart_to_kernel d d i (t-d j) h (g h) hh⟩
  have zz := congrArg (fun p : E=>p.2.1) hh
  change (g h).2.2.2 i-(t-d j)=0 at zz
  exact sub_eq_zero.mp zz

#print axioms seed_source_pair_branch
end
end LeanSuite.PPTSlot
