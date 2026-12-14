import Suite.FranklV10MaskedInfoTheorem
import Suite.FranklV10MaskedSubsetDeficit
import Suite.FranklV10MaskedObserveInjective
import Suite.FranklV10MaskedCurveOptimizer
import Suite.FranklV10MaskedInfoConditional

namespace FranklV10MaskedOrderInvariance
open Finset Function FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit
open FranklV10MaskedInfoChain FranklV10MaskedInfoConditional FranklV10MaskedInfoTheorem
open FranklV10MaskedCurveOptimizer FranklV10MaskedWorld FranklV10MaskedSubsetDeficit
open FranklV10MaskedObserveInjective FranklV10MaskedJointChain FranklV10MaskedObsChain
noncomputable section
variable {W : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def finiteWord (B : W→ℕ→Bool) (n : ℕ) (w : W) : Binary n := fun i => B w i

theorem binaryTrace_injective (n : ℕ) :
    Injective (trace (binaryBit (n := n)) n) := by
  intro u v h
  funext i
  rw [←binaryBit_fin u i,←binaryBit_fin v i,←historyDigit_trace (binaryBit (n := n)) u i.isLt,
    ←historyDigit_trace (binaryBit (n := n)) v i.isLt,h]

theorem prefix_entropy_finite_word (S : Finset W) (p : W→ℝ) (B : W→ℕ→Bool) (n : ℕ) :
    prefixEntropy S p B n=obsEntropy S p (finiteWord B n) := by
  have he (w : W) : trace B n w=trace binaryBit n (finiteWord B n w) := by
    apply (trace_congr_prefix (B := B) (B' := fun v => binaryBit (finiteWord B n v)) w ?_).trans
      (trace_pullback (finiteWord B n) binaryBit n w)
    intro k hk
    unfold binaryBit finiteWord
    dsimp only
    rw [dif_pos hk]
  rw [← observation_trace_entropy,show trace B n=trace binaryBit n ∘ finiteWord B n from funext he]
  exact observation_entropy_injective _ _ _ _ (binaryTrace_injective n)

def permWord {n : ℕ} (e : Fin n≃Fin n) : Binary n≃Binary n where
  toFun w := w ∘ e
  invFun w := w ∘ e.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

def permBits {n : ℕ} (e : Fin n≃Fin n) (B : W→ℕ→Bool) (w : W) (k : ℕ) : Bool :=
  if hk : k<n then B w (e ⟨k,hk⟩) else false

theorem permBits_fin {n : ℕ} (e : Fin n≃Fin n) (B : W→ℕ→Bool) (w : W) (k : Fin n) :
    permBits e B w k=B w (e k) := by
  unfold permBits
  rw [dif_pos k.isLt]

/-- The true output entropy is invariant under every finite reading
permutation. No probabilistic model assumptions are needed. -/
theorem permuted_reading_entropy {n : ℕ} (S : Finset W) (p : W→ℝ) (B : W→ℕ→Bool) (e : Fin n≃Fin n) :
    prefixEntropy S p (permBits e B) n=prefixEntropy S p B n := by
  rw [prefix_entropy_finite_word S p (permBits e B),prefix_entropy_finite_word S p B]
  have he : finiteWord (permBits e B) n=(permWord e) ∘ finiteWord B n := by
    funext w k
    exact permBits_fin e B w k
  rw [he,observation_entropy_equiv]

end
end FranklV10MaskedOrderInvariance
#print axioms FranklV10MaskedOrderInvariance.permuted_reading_entropy
