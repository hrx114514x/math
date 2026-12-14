import Suite.FranklV10MaskedInfoMixture
import Suite.FranklV10MaskedInfoDigit
import Suite.FranklV10MaskedWorldMaskEntropy
import Suite.FranklV10MaskedSite

namespace FranklV10MaskedInfoConditional
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedJointChain FranklV10MaskedObsChain FranklV10MaskedInfoMixture FranklV10MaskedInfoDigit
open FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy FranklV10MaskedSite
noncomputable section
variable {U V W : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem trace_congr_prefix {B B' : W→ℕ→Bool} {n : ℕ} (w : W)
    (h : ∀ k<n,B w k=B' w k) : trace B n w=trace B' n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (trace B n w,B w n)=(trace B' n w,B' w n)
    rw [h n (Nat.lt_succ_self n),ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]

theorem prefix_entropy_congr {B B' : W→ℕ→Bool} {n : ℕ} (S : Finset W) (p : W→ℝ)
    (h : ∀ w,∀ k<n,B w k=B' w k) :
    prefixEntropy S p B n=prefixEntropy S p B' n := by
  have hh : trace B n=trace B' n := funext (fun w => trace_congr_prefix w (h w))
  unfold prefixEntropy
  simp only [← FranklV10MaskedInformation.fiber_prefix,hh]

/-- The conditional entropy of the entire actual intersection given the
complete adaptive answers equals the exact expected masked-set entropy. -/
theorem actual_output_conditional_entropy (X : Words U) (Y : Words V) (n : ℕ) (R : Reading X.bit n) :
    let z := fun (uv : U×V) k => X.bit uv.1 k && Y.bit uv.2 k
    let f := fun uv : U×V => trace R.answer n uv.1
    let Ω := X.support×ˢY.support
    let P := fun uv : U×V => X.mass uv.1*Y.mass uv.2
    (∑ k∈range n,conditionalEntropy Ω P (fun uv => z uv k) (fun uv => (f uv,trace z k uv))) =
      ∑ u∈X.support,X.mass u*maskEntropy X Y n u := by
  dsimp only
  let z := fun (uv : U×V) k => X.bit uv.1 k && Y.bit uv.2 k
  let Ω := X.support×ˢY.support
  let P := fun uv : U×V => X.mass uv.1*Y.mass uv.2
  let f := trace R.answer n
  let g := fun uv : U×V => f uv.1
  let zb := fun (a : History n) (v : V) k => R.decode a k && Y.bit v k
  let out := fun uv : U×V => zb (f uv.1) uv.2
  have hP (uv : U×V) (huv : uv∈Ω) : 0≤P uv :=
    mul_nonneg (X.nn _ (mem_product.mp huv).1) (Y.nn _ (mem_product.mp huv).2)
  have heq (uv : U×V) (k : ℕ) (hk : k<n) : z uv k=out uv k := by
    unfold z out zb f
    rw [R.decode_eq uv.1 ⟨k,hk⟩]
  have heqTrace : trace z n=trace out n := funext (fun uv => trace_congr_prefix uv (heq uv))
  have hJ : jointPrefix Ω P g z n=jointPrefix Ω P g out n := by
    unfold jointPrefix
    rw [heqTrace]
  have hO : obsEntropy Ω P g=obsEntropy X.support X.mass f := by
    unfold obsEntropy
    apply sum_congr rfl
    intro a _
    rw [FranklV10MaskedTraceProduct.fiber_as_event,FranklV10MaskedTraceProduct.fiber_as_event]
    have hh := FranklV10MaskedProduct.product_cells X.support Y.support X.mass Y.mass
      (fun u => f u=a) (fun _ => True)
    have hq : FranklV10MaskedProduct.eventMass Y.support Y.mass (fun _ => True)=1 := by
      simp [FranklV10MaskedProduct.eventMass,Y.prob]
    rw [hq,mul_one] at hh
    simpa only [Ω,P,g,and_true] using congrArg FranklV10Coupling.entropyTerm hh
  have hM := joint_product_output_mixture X.support Y.support X.mass Y.mass f zb n Y.prob
  change jointPrefix Ω P g out n =
    obsEntropy X.support X.mass f+∑ a : History n,fiberMass X.support X.mass f a*prefixEntropy Y.support Y.mass (zb a) n at hM
  rw [joint_prefix_chain Ω P g z hP n,hO,hM] at hJ
  have hconditional := add_left_cancel hJ
  change (∑ k∈range n,conditionalEntropy Ω P (fun uv => z uv k) (fun uv => (g uv,trace z k uv)))=_
  rw [hconditional]
  rw [← sum_fiberwise_of_maps_to
    (show X.support.toSet.MapsTo f (univ : Finset (History n)) by intro _ _; simp)
    (fun u => X.mass u*maskEntropy X Y n u)]
  apply sum_congr rfl
  intro a _
  unfold fiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  congr 1
  have heu := (mem_filter.mp hu).2
  unfold maskEntropy
  apply prefix_entropy_congr
  intro v k hk
  unfold zb maskedBits
  rw [← heu,R.decode_eq u ⟨k,hk⟩]

end
end FranklV10MaskedInfoConditional
#print axioms FranklV10MaskedInfoConditional.actual_output_conditional_entropy
