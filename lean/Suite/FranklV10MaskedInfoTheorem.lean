import Suite.FranklV10MaskedInfoConditional
import Suite.FranklV10MaskedInfoCost

namespace FranklV10MaskedInfoTheorem
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedConcreteTotal
open FranklV10MaskedCoarsen FranklV10MaskedInfoChain FranklV10MaskedInfoLocal FranklV10MaskedInfoDigit
open FranklV10MaskedInfoConditional FranklV10MaskedInfoCost
open FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy FranklV10MaskedSite
noncomputable section
variable {U V W : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem trace_pullback (f : W→U) (A : U→ℕ→Bool) (k : ℕ) (w : W) :
    trace (fun w => A (f w)) k w=trace A k (f w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (trace (fun w => A (f w)) k w,A (f w) k)=(trace A k (f w),A (f w) k)
    rw [ih]

def localReadMain (X : Words U) (Y : Words V) {n : ℕ} (R : Reading X.bit n) (k : ℕ) :=
  ∑ a : History k, fiberMass X.support X.mass (trace R.answer k) a*
    bitEntropy ((fiberMass (X.support.filter (fun u => R.answer u k=true)) X.mass (trace R.answer k) a/
      fiberMass X.support X.mass (trace R.answer k) a)*siteRate Y.support Y.mass Y.bit (R.chooseSite k a))

def expectedDeficit (X : Words U) (Y : Words V) (n : ℕ) :=
  ∑ u∈X.support,X.mass u*(bitCost X Y n u-maskEntropy X Y n u)

/-- Exact adaptive information-chain bound (8) of the masked-prefix
note, for any independent finite Boolean word laws and exact adaptive
reading strategy. No fixed-coordinate or equal-marginal hypothesis. -/
theorem masked_information_theorem_three (X : Words U) (Y : Words V) (n : ℕ) (R : Reading X.bit n) :
    (∑ k∈range n,localReadMain X Y R k)-expectedDeficit X Y n≤outEntropy X Y n := by
  let z := fun (uv : U×V) k => X.bit uv.1 k && Y.bit uv.2 k
  let x := fun (uv : U×V) k => R.answer uv.1 k
  let Ω := X.support×ˢY.support
  let P := fun uv : U×V => X.mass uv.1*Y.mass uv.2
  let feature := fun (k : ℕ) (a : History k) (b : History n) => historyDigit n b (R.chooseSite k a)
  have hP₀ (uv : U×V) (huv : uv∈Ω) : 0≤P uv :=
    mul_nonneg (X.nn _ (mem_product.mp huv).1) (Y.nn _ (mem_product.mp huv).2)
  have hP : ∑ uv∈Ω,P uv=1 := product_normalized X.support Y.support X.mass Y.mass X.prob Y.prob
  have hchain := adaptive_feature_information Ω P x z n feature hP₀ hP
  have htrace (uv : U×V) (k : ℕ) : trace x k uv=trace R.answer k uv.1 :=
    trace_pullback Prod.fst R.answer k uv
  have htraceFun (k : ℕ) : trace x k = (fun uv => trace R.answer k uv.1) :=
    funext (fun uv => htrace uv k)
  simp only [htraceFun] at hchain
  have hcond := actual_output_conditional_entropy X Y n R
  dsimp only at hcond
  change (∑ k∈range n,conditionalEntropy Ω P (fun uv => z uv k)
      (fun uv => (trace R.answer n uv.1,trace z k uv))) =
        ∑ u∈X.support,X.mass u*maskEntropy X Y n u at hcond
  rw [hcond] at hchain
  have hstep (k : ℕ) (hk : k∈range n) :
      (conditionalEntropy Ω P (fun uv => feature k (trace R.answer k uv.1) (trace z n uv))
           (fun uv => trace R.answer k uv.1) -
       conditionalEntropy Ω P (fun uv => feature k (trace R.answer k uv.1) (trace z n uv))
           (fun uv => (trace R.answer k uv.1,x uv k))) =
        localReadMain X Y R k-localReadCost X Y R k := by
    let K : Fin n := ⟨k,mem_range.mp hk⟩
    let f := trace R.answer k
    let idx := R.chooseSite k
    have hx (u : U) : X.bit u (idx (f u))=R.answer u k := by
      change X.bit u (R.chooseSite K (trace R.answer K u))=R.answer u K
      rw [R.choose_eq u K, R.answer_eq u K]
    have hfeature : (fun uv : U×V => feature k (trace R.answer k uv.1) (trace z n uv)) =
        (fun uv : U×V => (X.bit uv.1 (idx (f uv.1)) && Y.bit uv.2 (idx (f uv.1)))) := by
      funext uv
      unfold feature
      have hkn : idx (f uv.1)<n := by
        change R.chooseSite K (trace R.answer K uv.1)<n
        rw [R.choose_eq uv.1 K]
        exact (R.order uv.1 K).isLt
      exact historyDigit_trace z uv hkn
    have hobs : (fun uv : U×V => (f uv.1,x uv k)) =
        (fun uv : U×V => (f uv.1,X.bit uv.1 (idx (f uv.1)))) :=
      funext (fun uv => congrArg (fun b => (f uv.1,b)) (hx uv.1).symm)
    have hSl : (X.support.filter fun u => X.bit u (idx (f u))=true) =
        (X.support.filter fun u => R.answer u k=true) := by
      ext u
      simp only [mem_filter,hx]
    have hlocal := selected_bit_entropies X.support Y.support X.mass Y.mass X.bit Y.bit f idx Y.prob
    dsimp only at hlocal
    rw [hSl] at hlocal
    change conditionalEntropy Ω P _ (fun uv => f uv.1) -
      conditionalEntropy Ω P _ (fun uv => (f uv.1,x uv k)) = _
    rw [hfeature,hobs]
    obtain ⟨hA,hB⟩ := hlocal
    rw [hA,hB]
    rfl
  rw [sum_congr rfl hstep,sum_sub_distrib,read_cost_permutation X Y R] at hchain
  unfold expectedDeficit outEntropy
  simp_rw [mul_sub,sum_sub_distrib]
  change _≤prefixEntropy Ω P z n
  linarith only [hchain]

end
end FranklV10MaskedInfoTheorem
#print axioms FranklV10MaskedInfoTheorem.masked_information_theorem_three
