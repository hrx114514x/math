import Suite.FKSSamplingAdaptiveOutput
import Suite.FKSSamplingDeterministicFixedGrid

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_adaptive_step_dyadic (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E)
    (g g' : ℚ) (L R : List (SamplingAtom E)) (i : ℕ)
    (I : ∀ a∈L,dyadic i a.1)
    (H : samplingAdaptiveStep ed y L g n B e₀=some (g',R)) :
    ∃ j ≤ i+B,∀ a∈R,dyadic j a.1 := by
  unfold samplingAdaptiveStep at H
  by_cases C : ∀ e,y e≤listSampleMarginal e L
  · rw [if_pos C] at H
    have E : L=R := congrArg Prod.snd (Option.some.inj H)
    rw [←E]
    exact ⟨i,by omega,I⟩
  · rw [if_neg C] at H
    cases F : samplingAdaptiveSelectedMove ed y L g e₀ with
    | none => rw [F] at H; contradiction
    | some M =>
      rw [F] at H
      dsimp only at H
      split at H
      · have E : L=R := congrArg Prod.snd (Option.some.inj H)
        rw [←E]
        exact ⟨i,by omega,I⟩
      · cases C : (samplingAdaptiveBacktrack y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g B).1 with
        | none => rw [C] at H; contradiction
        | some k =>
          rw [C] at H
          have V : mixLaw M ((1/2:ℚ)^k) L=R := congrArg Prod.snd (Option.some.inj H)
          rw [←V]
          have K : k≤B := (sampling_adaptive_search_first _ 1 B k C).1
          exact ⟨i+k,by omega,mixLaw_dyadic M i k L I⟩

theorem sampling_adaptive_run_dyadic (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E)
    (F : ℕ) (g : ℚ) (L R : List (SamplingAtom E)) (i : ℕ)
    (I : ∀ a∈L,dyadic i a.1) (H : samplingAdaptiveRun ed y n B e₀ F g L=some R) :
    ∃ j ≤ i+F*B,∀ a∈R,dyadic j a.1 := by
  induction F generalizing g L i with
  | zero =>
    unfold samplingAdaptiveRun at H
    split at H
    · injection H with H'
      subst R
      exact ⟨i,by omega,I⟩
    · contradiction
  | succ F IH =>
    unfold samplingAdaptiveRun at H
    split at H
    · injection H with H'
      subst R
      exact ⟨i,by omega,I⟩
    · split at H
      · contradiction
      · rename_i g' R' HH
        obtain ⟨j,J,I'⟩ := sampling_adaptive_step_dyadic ed y n B e₀ g g' L R' i I HH
        obtain ⟨k,K,D⟩ := IH g' R' j I' H
        exact ⟨k,by rw [Nat.succ_mul]; omega,D⟩

theorem sampling_adaptive_exact_output_grid (ed : E→Finset V) (y : E→ℚ) (n : ℕ) (e₀ : E)
    (L : List (SamplingAtom E)) (H : samplingAdaptiveReducedOutput ed y n e₀=some L) :
    ∃ D : ℕ,0<D ∧ D≤2^((samplingExplicitBitCap n+1)*samplingAdaptiveFuel n+samplingInputDenBits y) ∧
      ∀ a∈L,denominatorGrid D a.1 := by
  unfold samplingAdaptiveReducedOutput at H
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let B := samplingExplicitBitCap n+1
  let F := samplingAdaptiveFuel n
  let seq := (Finset.univ : Finset E).sort (·≤·)
  let g : ℚ := 1/(8*(n:ℚ))
  change (samplingAdaptiveRun ed y n B e₀ F g L₀).map (thinMany y seq)=some L at H
  cases C : samplingAdaptiveRun ed y n B e₀ F g L₀ with
  | none => simp [C] at H
  | some R =>
    rw [C] at H
    have HH : thinMany y seq R=L := Option.some.inj H
    rw [←HH]
    have I (a : SamplingAtom E) (ha : a∈L₀) : dyadic 0 a.1 := by
      rw [List.mem_singleton.mp ha]
      exact ⟨1,by norm_num⟩
    obtain ⟨j,J,JJ⟩ := sampling_adaptive_run_dyadic ed y n B e₀ F g L₀ R 0 I C
    let D := 2^j*samplingInputDen y
    have hD : 0<D := Nat.mul_pos (by positivity) (sampling_input_den_bit_bound y).1
    refine ⟨D,hD,?_,?_⟩
    · unfold D
      rw [pow_add]
      have JJ' : j≤B*F := by simpa only [zero_add,Nat.mul_comm] using J
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) JJ') (sampling_input_den_bit_bound y).2
    · apply denominatorGrid_thinMany
      · intro a ha
        exact denominatorGrid_multiple (Nat.dvd_mul_right _ _) (denominatorGrid_dyadic (JJ a ha))
      · intro e _
        exact denominatorGrid_multiple (Nat.dvd_mul_left _ _) (sampling_input_is_grid y e)

#print axioms sampling_adaptive_run_dyadic
#print axioms sampling_adaptive_exact_output_grid
end FKS

