import Suite.FKSSamplingOracleUpdateCharge
import Suite.FKSSamplingDeterministicRun
namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingReducedRunCharge (E : Type) where
  steps : List (Finset E×ℕ)
  ratOps : ℕ
  conflictChecks : ℕ

/-- Actual finite reduced run with the charged, materialized update.
The mixture adds at most two rational operations per old atom and
the chosen exponent many dyadic multiplications. -/
def samplingDeterministicRunCharged (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E) :
    ℕ→List (SamplingAtom E)→SamplingReducedRunCharge E
  | 0,_ => ⟨[],0,0⟩
  | N+1,L =>
    let U := samplingDeterministicUpdateCharged ed y L n B e₀
    match U.move with
    | none => ⟨[],U.ratOps,U.conflictChecks⟩
    | some (m,i) =>
      let R := samplingDeterministicRunCharged ed y n B e₀ N (mixLaw m ((1/2:ℚ)^i) L)
      ⟨(m,i)::R.steps,U.ratOps+(2*L.length+i+1)+R.ratOps,U.conflictChecks+R.conflictChecks⟩

theorem sampling_deterministic_run_charged_result (ed : E→Finset V) (y : E→ℚ)
    (n B : ℕ) (e₀ : E) (N : ℕ) (L : List (SamplingAtom E)) :
    (samplingDeterministicRunCharged ed y n B e₀ N L).steps=samplingDeterministicRun ed y n B e₀ N L := by
  induction N generalizing L with
  | zero => rfl
  | succ N ih =>
    cases H : samplingDeterministicUpdate ed y L n B e₀ with
    | none => simp only [samplingDeterministicRunCharged,samplingDeterministicRun,
        sampling_deterministic_update_charged_result,H]
    | some x =>
      rcases x with ⟨m,i⟩
      simp only [samplingDeterministicRunCharged,samplingDeterministicRun,
        sampling_deterministic_update_charged_result,H,ih]

theorem sampling_reduced_update_rat_budget_mono (N B : ℕ) : Monotone (fun K=>samplingReducedUpdateRatBudget N K B) := by
  intro K L H
  change samplingReducedUpdateRatBudget N K B≤samplingReducedUpdateRatBudget N L B
  dsimp only [samplingReducedUpdateRatBudget,samplingOracleMoveBound]
  gcongr

theorem sampling_reduced_update_conflict_budget_mono (N : ℕ) :
    Monotone (samplingReducedUpdateConflictBudget N) := by
  intro K L H
  change samplingReducedUpdateConflictBudget N K≤samplingReducedUpdateConflictBudget N L
  dsimp only [samplingReducedUpdateConflictBudget]
  gcongr

/-- Aggregate bound through the actual dyadic/update sequence.
The upper bound uses the largest possibly visited list length; the
search never enumerates the entire matching universe. -/
theorem sampling_deterministic_run_charged_budget (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n B N : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ L, SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let k := L.length+N
    let run := samplingDeterministicRunCharged ed y n B e₀ N L
    run.ratOps≤N*(samplingReducedUpdateRatBudget (Fintype.card E) k B+(2*k+B+1)) ∧
    run.conflictChecks≤N*samplingReducedUpdateConflictBudget (Fintype.card E) k := by
  induction N generalizing L with
  | zero => simp [samplingDeterministicRunCharged]
  | succ N ih =>
    let k := L.length+(N+1)
    let U := samplingDeterministicUpdateCharged ed y L n B e₀
    let b := samplingReducedUpdateRatBudget (Fintype.card E) k B+(2*k+B+1)
    let c := samplingReducedUpdateConflictBudget (Fintype.card E) k
    have hl : L.length≤k := by unfold k; omega
    have hu := sampling_deterministic_update_charged_budget ed y L n B e₀ hL (fun e=>(hy e).1)
    have hU : U.ratOps≤samplingReducedUpdateRatBudget (Fintype.card E) k B :=
      hu.1.trans (sampling_reduced_update_rat_budget_mono _ _ hl)
    have hC : U.conflictChecks≤c := hu.2.trans (sampling_reduced_update_conflict_budget_mono _ hl)
    have hBranch := sampling_deterministic_update_correct ed x y L n B hn e₀ hnE hY hy hL hRed hne
      hExp (hStable L hL)
    have Hmove : U.move=samplingDeterministicUpdate ed y L n B e₀ :=
      sampling_deterministic_update_charged_result _ _ _ _ _ _
    change (samplingDeterministicRunCharged ed y n B e₀ (N+1) L).ratOps≤(N+1)*b ∧
      (samplingDeterministicRunCharged ed y n B e₀ (N+1) L).conflictChecks≤(N+1)*c
    cases H : U.move with
    | none =>
      have H0 : (samplingDeterministicUpdateCharged ed y L n B e₀).move=none := H
      simp only [samplingDeterministicRunCharged,H0,Nat.succ_mul]
      change U.ratOps≤N*b+b ∧ U.conflictChecks≤N*c+c
      exact ⟨(hU.trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _),
        hC.trans (Nat.le_add_left _ _)⟩
    | some a =>
      rcases a with ⟨m,i⟩
      have H' : samplingDeterministicUpdate ed y L n B e₀=some (m,i) := Hmove.symm.trans H
      rw [H'] at hBranch
      obtain ⟨hi,hStep⟩ := hBranch
      let R := mixLaw m ((1/2:ℚ)^i) L
      have hRL : SamplingListProbability ed R := hStep.probability
      have hLen : R.length+N=k := by
        simp [R,k,mixLaw]
        omega
      have hIH := ih R hRL
      change (samplingDeterministicRunCharged ed y n B e₀ N R).ratOps≤
        N*(samplingReducedUpdateRatBudget (Fintype.card E) (R.length+N) B+(2*(R.length+N)+B+1)) ∧
        (samplingDeterministicRunCharged ed y n B e₀ N R).conflictChecks≤
          N*samplingReducedUpdateConflictBudget (Fintype.card E) (R.length+N) at hIH
      rw [hLen] at hIH
      have hMix : U.ratOps+(2*L.length+i+1)≤b := Nat.add_le_add hU (by omega)
      have H0 : (samplingDeterministicUpdateCharged ed y L n B e₀).move=some (m,i) := H
      simp only [samplingDeterministicRunCharged,H0,Nat.succ_mul,Nat.zero_mul,Nat.zero_add]
      rw [← two_mul L.length]
      change U.ratOps+(2*L.length+i+1)+(samplingDeterministicRunCharged ed y n B e₀ N R).ratOps≤N*b+b ∧
        U.conflictChecks+(samplingDeterministicRunCharged ed y n B e₀ N R).conflictChecks≤N*c+c
      constructor
      · apply (Nat.add_le_add hMix _).trans (Nat.add_comm _ _).le
        simpa [b,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hIH.1
      · exact (Nat.add_le_add hC hIH.2).trans (Nat.add_comm _ _).le

#print axioms sampling_deterministic_run_charged_result
#print axioms sampling_deterministic_run_charged_budget
end FKS
