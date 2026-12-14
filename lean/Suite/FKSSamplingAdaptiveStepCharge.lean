import Suite.FKSSamplingAdaptiveMoveCharge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingAdaptiveStepCharge (E : Type) where
  next : Option (ℚ×List (SamplingAtom E))
  scalars : ℕ
  conflicts : ℕ

def samplingAdaptivePowHalve : ℕ→ℚ
  | 0 => 1
  | k+1 => samplingAdaptivePowHalve k / 2

theorem sampling_adaptive_pow_halve (k : ℕ) : samplingAdaptivePowHalve k=(1/2:ℚ)^k := by
  induction k with
  | zero => rfl
  | succ k IH => rw [samplingAdaptivePowHalve,IH,pow_succ]; ring

/-- Observer for the actual adaptive step. It materializes input marginals,
counts the real retry tests, and replays the accepted dyadic power by
exact divisions before scaling each existing atom once. -/
def samplingAdaptiveStepCharged (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E)) (g : ℚ)
    (n B : ℕ) (e₀ : E) : SamplingAdaptiveStepCharge E :=
  let v := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>listSampleMarginal e L)
  let m := Fintype.card E
  let init := m*(L.length+1)
  if ∀ e,y e≤v e then ⟨some (g,L),init,0⟩ else
    let S := samplingAdaptiveMoveCharged ed y L g e₀
    let paid := init+S.scalars
    match S.move with
    | none => ⟨none,paid,S.conflicts⟩
    | some M =>
      let δ := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>max (y e+g-v e) 0)
      let D := (Finset.univ.image δ).max' ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)
      let a := samplingAdaptiveIncidence M
      let s := samplingAdaptiveSlope y v a g
      let work := paid+m^2+10*m+6
      if s<(n:ℚ)*g*D then ⟨some (g/2,L),work,S.conflicts⟩ else
        let R := samplingAdaptiveBacktrack y v a g B
        let post := work+samplingAdaptiveBacktrackScalarOps y v a g B
        match R.1 with
        | none => ⟨none,post,S.conflicts⟩
        | some k => ⟨some (g,mixLaw M (samplingAdaptivePowHalve k) L),post+(k+L.length+1),S.conflicts⟩

theorem sampling_adaptive_step_charged_result (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (g : ℚ) (n B : ℕ) (e₀ : E) :
    (samplingAdaptiveStepCharged ed y L g n B e₀).next=samplingAdaptiveStep ed y L g n B e₀ := by
  have hKeys (e : E) : e∈(Finset.univ : Finset E).sort (·≤·) := by simp
  simp only [samplingAdaptiveStepCharged,samplingAdaptiveStep,sampling_gaussian_cache_eq _ hKeys,
    sampling_adaptive_move_charged_result,samplingDeficitMaximum,samplingDeficitRat]
  split
  · rfl
  · cases C : samplingAdaptiveSelectedMove ed y L g e₀ with
    | none => simp [C]
    | some M =>
      simp only [C]
      change _ = (if samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g <
        (n:ℚ)*g*(Finset.univ.image (fun e=>max (y e+g-listSampleMarginal e L) 0)).max' _ then _
        else _)
      split
      · rfl
      · cases K : (samplingAdaptiveBacktrack y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g B).1 <;>
          simp [K,sampling_adaptive_pow_halve]

def samplingAdaptiveStepScalarBudget (m K B : ℕ) : ℕ :=
  m*(K+1)+samplingReducedUpdateRatBudget m K 0+m^2+10*m+6+
    12*m+(B+1)*(9*m+6)+(B+K+1)

theorem sampling_adaptive_step_charged_budget (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (g : ℚ) (n B : ℕ) (e₀ : E)
    (hL : SamplingListProbability ed L) (hY : ∀ e,0≤y e) :
    (samplingAdaptiveStepCharged ed y L g n B e₀).scalars≤
        samplingAdaptiveStepScalarBudget (Fintype.card E) L.length B ∧
    (samplingAdaptiveStepCharged ed y L g n B e₀).conflicts≤
        samplingReducedUpdateConflictBudget (Fintype.card E) L.length := by
  let m := Fintype.card E
  let K := L.length
  let v := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>listSampleMarginal e L)
  let S := samplingAdaptiveMoveCharged ed y L g e₀
  obtain ⟨A,C⟩ := sampling_adaptive_move_charged_budget ed y L g e₀ hL hY
  have AA : S.scalars≤samplingReducedUpdateRatBudget m K 0 := A
  unfold samplingAdaptiveStepCharged
  dsimp only
  by_cases HS : ∀ e,y e≤v e
  · rw [if_pos HS]
    constructor
    · change m*(K+1)≤samplingAdaptiveStepScalarBudget m K B
      unfold samplingAdaptiveStepScalarBudget
      omega
    · exact Nat.zero_le _
  · rw [if_neg HS]
    split
    · refine ⟨?_,C⟩
      change m*(K+1)+S.scalars≤samplingAdaptiveStepScalarBudget m K B
      unfold samplingAdaptiveStepScalarBudget
      omega
    · rename_i M HM
      have BB := sampling_adaptive_backtrack_scalar_budget y v (samplingAdaptiveIncidence M) g B
      split
      · refine ⟨?_,C⟩
        change m*(K+1)+S.scalars+m^2+10*m+6≤samplingAdaptiveStepScalarBudget m K B
        unfold samplingAdaptiveStepScalarBudget
        omega
      · split
        · refine ⟨?_,C⟩
          change m*(K+1)+S.scalars+m^2+10*m+6+
            samplingAdaptiveBacktrackScalarOps y v (samplingAdaptiveIncidence M) g B≤_
          unfold samplingAdaptiveStepScalarBudget
          dsimp only [m,K] at AA ⊢
          omega
        · rename_i k HK
          have KQ : k≤B := (sampling_adaptive_search_first _ 1 B k HK).1
          refine ⟨?_,C⟩
          change m*(K+1)+S.scalars+m^2+10*m+6+
            samplingAdaptiveBacktrackScalarOps y v (samplingAdaptiveIncidence M) g B+(k+K+1)≤_
          unfold samplingAdaptiveStepScalarBudget
          dsimp only [m,K] at AA ⊢
          omega

#print axioms sampling_adaptive_step_charged_result
#print axioms sampling_adaptive_step_charged_budget
end FKS

