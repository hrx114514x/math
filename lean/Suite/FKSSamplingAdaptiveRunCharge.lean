import Suite.FKSSamplingAdaptiveStepCharge
import Suite.FKSSamplingAdaptiveOutput

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingAdaptiveRunCharge (E : Type) where
  law : Option (List (SamplingAtom E))
  scalars : ℕ
  conflicts : ℕ

def samplingAdaptiveRunCharged (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E) :
    ℕ → ℚ → List (SamplingAtom E) → SamplingAdaptiveRunCharge E
  | 0,_,L =>
    ⟨if ∀ e,y e≤listSampleMarginal e L then some L else none,Fintype.card E*(L.length+1),0⟩
  | F+1,g,L =>
    let scan := Fintype.card E*(L.length+1)
    if ∀ e,y e≤listSampleMarginal e L then ⟨some L,scan,0⟩ else
      let S := samplingAdaptiveStepCharged ed y L g n B e₀
      match S.next with
      | none => ⟨none,scan+S.scalars,S.conflicts⟩
      | some (g',R) =>
        let Q := samplingAdaptiveRunCharged ed y n B e₀ F g' R
        ⟨Q.law,scan+S.scalars+Q.scalars,S.conflicts+Q.conflicts⟩

theorem sampling_adaptive_run_charged_result (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E)
    (F : ℕ) (g : ℚ) (L : List (SamplingAtom E)) :
    (samplingAdaptiveRunCharged ed y n B e₀ F g L).law=samplingAdaptiveRun ed y n B e₀ F g L := by
  induction F generalizing g L with
  | zero => rfl
  | succ F IH =>
    simp only [samplingAdaptiveRunCharged,samplingAdaptiveRun,sampling_adaptive_step_charged_result]
    split
    · rfl
    · cases C : samplingAdaptiveStep ed y L g n B e₀ with
      | none => simp [C]
      | some U =>
        obtain ⟨g',R⟩ := U
        simp only [C]
        exact IH g' R

theorem sampling_adaptive_scalar_budget_monotone (m B : ℕ) {K T : ℕ} (H : K≤T) :
    samplingAdaptiveStepScalarBudget m K B≤samplingAdaptiveStepScalarBudget m T B := by
  unfold samplingAdaptiveStepScalarBudget samplingReducedUpdateRatBudget samplingOracleMoveBound
  dsimp only
  gcongr

theorem sampling_adaptive_conflict_budget_monotone (m : ℕ) {K T : ℕ} (H : K≤T) :
    samplingReducedUpdateConflictBudget m K≤samplingReducedUpdateConflictBudget m T := by
  unfold samplingReducedUpdateConflictBudget
  dsimp only
  gcongr

theorem sampling_adaptive_run_charged_budget (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ)
    (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n)
    (F T : ℕ) (g : ℚ) (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (G : samplingGammaRat n≤g) (TL : L.length+F≤T) :
    let B := samplingExplicitBitCap n+1
    let m := Fintype.card E
    let R := samplingAdaptiveRunCharged ed y n B e₀ F g L
    R.scalars≤(F+1)*(m*(T+1)+samplingAdaptiveStepScalarBudget m T B) ∧
    R.conflicts≤F*samplingReducedUpdateConflictBudget m T := by
  let B := samplingExplicitBitCap n+1
  let m := Fintype.card E
  let cap := m*(T+1)+samplingAdaptiveStepScalarBudget m T B
  let ccap := samplingReducedUpdateConflictBudget m T
  change (samplingAdaptiveRunCharged ed y n B e₀ F g L).scalars≤(F+1)*cap ∧
    (samplingAdaptiveRunCharged ed y n B e₀ F g L).conflicts≤F*ccap
  have scan (L : List (SamplingAtom E)) (S : L.length≤T) :
      m*(L.length+1)≤m*(T+1) := by gcongr
  induction F generalizing g L with
  | zero =>
    simp only [samplingAdaptiveRunCharged,Nat.zero_add,one_mul,zero_mul]
    have H := scan L (by omega)
    exact ⟨H.trans (Nat.le_add_right _ _),le_rfl⟩
  | succ F IH =>
    have H := scan L (by omega)
    by_cases S : ∀ e,y e≤listSampleMarginal e L
    · simp only [samplingAdaptiveRunCharged,if_pos S]
      refine ⟨H.trans ?_,by omega⟩
      simp only [Nat.add_mul,one_mul]
      unfold cap
      omega
    · have Q := sampling_adaptive_actual_progress ed x y L n hn e₀ g G S hnE hY hy hL hRed hne (hStable L hL)
      obtain ⟨g',R,STEP,RG,RP,RL⟩ :
          ∃ g' R, samplingAdaptiveStep ed y L g n B e₀=some (g',R) ∧
            samplingGammaRat n≤g' ∧ SamplingListProbability ed R ∧ R.length≤L.length+1 := by
        rcases Q with ⟨F,GG,_⟩|⟨M,k,_,_,F,P,LN,_⟩
        · exact ⟨g/2,L,F,GG,hL,by omega⟩
        · exact ⟨g,mixLaw M ((1/2:ℚ)^k) L,F,G,P,LN.le⟩
      let U := samplingAdaptiveStepCharged ed y L g n B e₀
      have U' : U.next=some (g',R) := (sampling_adaptive_step_charged_result ed y L g n B e₀).trans STEP
      obtain ⟨RS,RC⟩ := sampling_adaptive_step_charged_budget ed y L g n B e₀ hL hy
      have RS' : U.scalars≤samplingAdaptiveStepScalarBudget m T B :=
        RS.trans (sampling_adaptive_scalar_budget_monotone m B (by omega))
      have RC' : U.conflicts≤ccap :=
        RC.trans (sampling_adaptive_conflict_budget_monotone m (by omega))
      obtain ⟨P,Q⟩ := IH g' R RP RG (by omega)
      have EU : (samplingAdaptiveStepCharged ed y L g n B e₀).next=some (g',R) := U'
      simp only [samplingAdaptiveRunCharged,if_neg S,EU]
      change m*(L.length+1)+U.scalars+(samplingAdaptiveRunCharged ed y n B e₀ F g' R).scalars≤
          (F+1+1)*cap ∧
        U.conflicts+(samplingAdaptiveRunCharged ed y n B e₀ F g' R).conflicts≤(F+1)*ccap
      simp only [Nat.add_mul,one_mul] at P ⊢
      have CC : m*(L.length+1)+U.scalars≤cap := Nat.add_le_add H RS'
      omega

#print axioms sampling_adaptive_run_charged_result
#print axioms sampling_adaptive_run_charged_budget
end FKS

