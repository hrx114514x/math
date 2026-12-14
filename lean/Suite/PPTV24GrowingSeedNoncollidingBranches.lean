import Suite.PPTV24GrowingSeedComplexSimpleChart
import Suite.PPTV24GrowingSeedComplexHzero
import Suite.PPTV24GrowingSeedCollisionOtherLabels
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_simple_singleton_complex_branch (d s : B→ℂ) (hd : Function.Injective d)
    (i : B) (ex : ∀ k, k≠i → s i≠-(d i+d k)) :
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧
      g 0=(0,-s i*d i-(d i)^2,s i,Pi.single i 1) ∧
      ∀ᶠ h in 𝓝 (0:ℂ), seedComplexSimpleChart d s (seedComplexOff d s) i 1 (g h)=(h,0,0,0) := by
  have e := seed_complex_hzero_singleton d s i
  have b : (∑ j,(s i-s j)*(Pi.single i 1:B→ℂ) j)=0 := congrArg (fun x : E=>x.2.2.1) e
  have t (k : B) : (-s i*d i-(d i)^2+s i*d k+(d k)^2)*(Pi.single i 1:B→ℂ) k=0 := by
    have H := congrArg (fun x : E=>x.2.2.2 k) e
    change _ + (0:ℂ)*(∑ j,seedComplexOff d s k j*(Pi.single i 1:B→ℂ) j)=0 at H
    simpa only [zero_mul,add_zero] using H
  exact seedComplexSimpleChart_continuation d s (seedComplexOff d s) i 1 _ _ _ (by simp) b t
    (fun ξ τ η ei b a=>seed_hzero_singleton_simple_general_s d s hd i ex ξ τ η ei a b)

theorem seed_simple_pair_complex_branch (d s : B→ℂ) (hd : Function.Injective d)
    (i j : B) (ij : i≠j)
    (exi : -(d i+d j)≠s i) (exj : -(d i+d j)≠s j) :
    let t := -(d i+d j)
    let y : B→ℂ := Pi.single i 1 + Pi.single j (-(t-s i)/(t-s j))
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧ g 0=(0,d i*d j,t,y) ∧
      ∀ᶠ h in 𝓝 (0:ℂ), seedComplexSimpleChart d s (seedComplexOff d s) i 1 (g h)=(h,0,0,0) := by
  dsimp only
  let t := -(d i+d j)
  let z := d i*d j
  let y : B→ℂ := Pi.single i 1 + Pi.single j (-(t-s i)/(t-s j))
  have e := seed_complex_hzero_pair d s i j ij (sub_ne_zero.mpr exj)
  have b : (∑ k,(t-s k)*y k)=0 := congrArg (fun x : E=>x.2.2.1) e
  have a (k : B) : (z+t*d k+(d k)^2)*y k=0 := by
    have H := congrArg (fun x : E=>x.2.2.2 k) e
    change _+(0:ℂ)*(∑ j,seedComplexOff d s k j*y j)=0 at H
    simpa only [zero_mul,add_zero] using H
  have yi : y i=1 := by simp [y,Pi.single_apply,ij]
  exact seedComplexSimpleChart_continuation d s (seedComplexOff d s) i 1 z t y yi b a
    (fun ξ τ η ei b a=>seed_hzero_pair_simple_general_s d s hd i j ij exi exj ξ τ η ei a b)

#print axioms seed_simple_singleton_complex_branch
#print axioms seed_simple_pair_complex_branch
end
end LeanSuite.PPTSlot
