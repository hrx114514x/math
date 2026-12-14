import Suite.FKSSamplingCapacityCompressGeneral
import Suite.FKSSamplingExecutableCompressionBits

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {E : Type} [DecidableEq E] [Fintype E]

theorem cap_sampling_exec_compress_product_bound (cols : List E) (hCols : ∀ e,e∈cols)
    (ok : Finset E→Prop) (n : ℕ) (L R : List (SamplingAtom E)) (C : ℕ)
    (hL : CapSamplingListProbability ok L) (hn : L.length<n)
    (hRun : samplingExecCompress cols n L=some (R,C)) :
    C≤samplingCircuitPivotBound (Fintype.card E)^L.length := by
  let B := samplingCircuitPivotBound (Fintype.card E)
  have hB : 1≤B := sampling_circuit_pivot_bound_pos _
  induction n generalizing L R C with
  | zero => omega
  | succ n ih =>
    by_cases H : L.length≤Fintype.card E+1
    · have HC : 1=C := by
        simp only [samplingExecCompress,if_pos H,Option.some.injEq,Prod.mk.injEq] at hRun
        exact hRun.2
      rw [← HC]
      exact one_le_pow₀ hB
    obtain ⟨P,p,hP,_,hLen,hLaw,_,_⟩ :=
      cap_sampling_exec_compress_prefix_correct cols hCols ok L hL (by omega)
    obtain ⟨S,c,hS,_,_,_,_,_⟩ :=
      cap_sampling_exec_compress_correct cols hCols ok n P hLaw (by omega)
    have hp := sampling_exec_compress_prefix_pivot_bound cols hCols L P p (by omega) hP
    have hc := ih P S c hLaw (by omega) hS
    have HC : p*c=C := by
      simp only [samplingExecCompress,if_neg H,hP] at hRun
      change Option.bind (samplingExecCompress cols n P) _=some (R,C) at hRun
      rw [hS] at hRun
      change some (S,p*c)=some (R,C) at hRun
      exact congrArg Prod.snd (Option.some.inj hRun)
    rw [← HC]
    calc
      _ ≤ B*B^P.length := Nat.mul_le_mul hp hc
      _ = B^(P.length+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right hB (by omega)

#print axioms cap_sampling_exec_compress_product_bound
end FKS
