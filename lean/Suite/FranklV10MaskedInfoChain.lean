import Suite.FranklV10MaskedObsChain
import Suite.FranklV10MaskedConcreteTotal

namespace FranklV10MaskedInfoChain
open Finset FranklV10MaskedConcreteChain FranklV10MaskedConcreteTotal FranklV10MaskedInformation
open FranklV10MaskedCoarsen FranklV10MaskedJointChain FranklV10MaskedObsChain
noncomputable section
variable {W : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem observation_trace_entropy (S : Finset W) (p : W→ℝ) (B : W→ℕ→Bool) (n : ℕ) :
    obsEntropy S p (trace B n)=prefixEntropy S p B n := by
  simp only [obsEntropy,prefixEntropy,fiber_prefix]

theorem concrete_conditionals_sum (S : Finset W) (p : W→ℝ) (B : W→ℕ→Bool)
    (hp₀ : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (n : ℕ) :
    prefixEntropy S p B n=∑ k∈range n,conditionalEntropy S p (fun w => B w k) (trace B k) := by
  rw [concrete_entropy_chain S p B hp₀ hp]
  simp only [conditionalEntropy]
  simp_rw [fiber_appended]
  simp only [fiber_prefix]

/-- General finite adaptive information chain: the current output
feature can be any function of the preceding input answers and the
full output word. The lower bound discards all output information
except this feature at each step. -/
theorem adaptive_feature_information (S : Finset W) (p : W→ℝ)
    (X Z : W→ℕ→Bool) (n : ℕ) (feat : (k : ℕ)→History k→History n→Bool)
    (hp₀ : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) :
    (∑ k∈range n,conditionalEntropy S p (fun w => Z w k)
      (fun w => (trace X n w,trace Z k w)))+
    (∑ k∈range n,
      (conditionalEntropy S p (fun w => feat k (trace X k w) (trace Z n w)) (trace X k) -
       conditionalEntropy S p (fun w => feat k (trace X k w) (trace Z n w))
         (fun w => (trace X k w,X w k))))≤prefixEntropy S p Z n := by
  have hswap := observation_entropy_equiv S p
    (fun w => (trace X n w,trace Z n w)) (Equiv.prodComm (History n) (History n))
  change jointPrefix S p (trace Z n) X n=jointPrefix S p (trace X n) Z n at hswap
  rw [joint_prefix_chain S p (trace Z n) X hp₀ n,joint_prefix_chain S p (trace X n) Z hp₀ n,
    observation_trace_entropy,observation_trace_entropy,concrete_conditionals_sum S p X hp₀ hp] at hswap
  have hlocal (k : ℕ) :
      conditionalEntropy S p (fun w => X w k) (fun w => (trace Z n w,trace X k w))≤
      conditionalEntropy S p (fun w => X w k)
        (fun w => (trace X k w,feat k (trace X k w) (trace Z n w))) :=
    conditional_entropy_coarsen S p hp₀ (fun w => X w k) (fun w => (trace Z n w,trace X k w))
      (fun h => (h.2,feat k h.2 h.1))
  have hsym (k : ℕ) :=
    conditional_bit_information_symmetry S p (trace X k) (fun w => X w k)
      (fun w => feat k (trace X k w) (trace Z n w)) hp₀
  simp_rw [← hsym,sum_sub_distrib]
  have hh := sum_le_sum (fun k (_ : k∈range n) => hlocal k)
  linarith only [hh,hswap]

end
end FranklV10MaskedInfoChain
#print axioms FranklV10MaskedInfoChain.adaptive_feature_information
