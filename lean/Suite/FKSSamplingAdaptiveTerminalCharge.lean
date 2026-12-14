import Suite.FKSSamplingAdaptiveRunCharge
import Suite.FKSSamplingAdaptiveGrid
import Suite.FKSSamplingAdaptiveFuelPolynomial

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
set_option maxRecDepth 2200
attribute [local irreducible] samplingAdaptiveFuel samplingAdaptiveAcceptCap samplingExplicitBitCap
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveFinishCharged (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) :
    SamplingAdaptiveRunCharge E :=
  match R.law with
  | none => R
  | some L =>
    let T := samplingThinManyCharged y ((Finset.univ : Finset E).sort (·≤·)) L
    ⟨some T.value,R.scalars+T.ratOps,R.conflicts⟩

theorem sampling_adaptive_finish_charged_result (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) :
    (samplingAdaptiveFinishCharged y R).law=
      R.law.map (thinMany y ((Finset.univ : Finset E).sort (·≤·))) := by
  unfold samplingAdaptiveFinishCharged
  cases H : R.law
  · simp only [H,Option.map_none] <;> rfl
  · simp only [H,Option.map_some,sampling_thin_many_charged_result] <;> rfl

theorem sampling_adaptive_finish_charged_bound (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) (T : ℕ)
    (H : ∀ L,R.law=some L → L.length≤T) :
    (samplingAdaptiveFinishCharged y R).scalars ≤ R.scalars+Fintype.card E*(3*(T+Fintype.card E)+1) ∧
      (samplingAdaptiveFinishCharged y R).conflicts=R.conflicts := by
  unfold samplingAdaptiveFinishCharged
  cases WR : R.law with
  | none => exact ⟨Nat.le_add_right _ _,rfl⟩
  | some L =>
    have Q := sampling_thin_many_charged_budget y ((Finset.univ : Finset E).sort (·≤·)) L
    have LT := H L WR
    have S : ((Finset.univ : Finset E).sort (·≤·)).length=Fintype.card E := by simp
    rw [S] at Q
    refine ⟨Nat.add_le_add_left (Q.trans ?_) _,rfl⟩
    gcongr

def samplingAdaptiveReducedOutputCharged (ed : E→Finset V) (y : E→ℚ) (n : ℕ) (e₀ : E) :
    SamplingAdaptiveRunCharge E :=
  samplingAdaptiveFinishCharged y
    (samplingAdaptiveRunCharged ed y n (samplingExplicitBitCap n+1) e₀
      (samplingAdaptiveFuel n) (1/(8*(n:ℚ))) [(1,∅)])

theorem sampling_adaptive_reduced_charged_result (ed : E→Finset V) (y : E→ℚ) (n : ℕ) (e₀ : E) :
    (samplingAdaptiveReducedOutputCharged ed y n e₀).law=samplingAdaptiveReducedOutput ed y n e₀ := by
  unfold samplingAdaptiveReducedOutputCharged
  refine (sampling_adaptive_finish_charged_result y _).trans ?_
  unfold samplingAdaptiveReducedOutput
  exact congrArg (fun r : Option (List (SamplingAtom E)) => r.map (thinMany y ((Finset.univ : Finset E).sort (·≤·))))
    (sampling_adaptive_run_charged_result ed y n (samplingExplicitBitCap n+1) e₀
      (samplingAdaptiveFuel n) (1/(8*(n:ℚ))) [(1,∅)])

theorem sampling_adaptive_step_length (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E)
    (g g' : ℚ) (L R : List (SamplingAtom E))
    (H : samplingAdaptiveStep ed y L g n B e₀=some (g',R)) : R.length≤L.length+1 := by
  unfold samplingAdaptiveStep at H
  by_cases C : ∀ e,y e≤listSampleMarginal e L
  · rw [if_pos C] at H
    have E : L=R := congrArg Prod.snd (Option.some.inj H)
    rw [←E]
    omega
  · rw [if_neg C] at H
    cases F : samplingAdaptiveSelectedMove ed y L g e₀ with
    | none => rw [F] at H; contradiction
    | some M =>
      rw [F] at H
      dsimp only at H
      split at H
      · have E : L=R := congrArg Prod.snd (Option.some.inj H)
        rw [←E]
        omega
      · cases C : (samplingAdaptiveBacktrack y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g B).1 with
        | none => rw [C] at H; contradiction
        | some k =>
          rw [C] at H
          have V : mixLaw M ((1/2:ℚ)^k) L=R := congrArg Prod.snd (Option.some.inj H)
          rw [←V]
          simp [mixLaw]

theorem sampling_adaptive_run_length (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E)
    (F : ℕ) (g : ℚ) (L R : List (SamplingAtom E))
    (H : samplingAdaptiveRun ed y n B e₀ F g L=some R) :
    R.length≤L.length+F := by
  induction F generalizing g L with
  | zero =>
    unfold samplingAdaptiveRun at H
    split at H
    · injection H with U
      rw [←U]
      omega
    · contradiction
  | succ F IH =>
    unfold samplingAdaptiveRun at H
    split at H
    · injection H with U
      rw [←U]
      omega
    · split at H
      · contradiction
      · rename_i g' L' O
        have C := sampling_adaptive_step_length ed y n B e₀ g g' L L' O
        have J := IH g' L' H
        omega


theorem sampling_adaptive_reduced_charged_law_grid (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ)
    (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let B := samplingExplicitBitCap n+1
    let F := samplingAdaptiveFuel n
    let U := samplingAdaptiveReducedOutputCharged ed y n e₀
    ∃ L D, U.law=some L ∧ SamplingListProbability ed L ∧
      L.length≤1+samplingAdaptiveAcceptCap n+Fintype.card E ∧ (∀ e,listSampleMarginal e L=y e) ∧
      0<D ∧ D≤2^(B*F+samplingInputDenBits y) ∧ (∀ a∈L,denominatorGrid D a.1) := by
  dsimp only
  obtain ⟨L,LE,LP,LL,LM⟩ := sampling_adaptive_reduced_output ed x y n hn e₀ hnE hY hy hRed hne hStable
  obtain ⟨D,DP,DV,DG⟩ := sampling_adaptive_exact_output_grid ed y n e₀ L LE
  exact ⟨L,D,(sampling_adaptive_reduced_charged_result ed y n e₀).trans LE,LP,LL,LM,DP,DV,DG⟩

theorem sampling_adaptive_finish_run_charged_budget (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n)
    (F T : ℕ) (g : ℚ) (L : List (SamplingAtom E))
    (hL : SamplingListProbability ed L) (G : samplingGammaRat n≤g) (LT : L.length+F≤T) :
    let B := samplingExplicitBitCap n+1
    let m := Fintype.card E
    let W := samplingAdaptiveRunCharged ed y n B e₀ F g L
    let U := samplingAdaptiveFinishCharged y W
    U.scalars≤(F+1)*(m*(T+1)+samplingAdaptiveStepScalarBudget m T B)+m*(3*(T+m)+1) ∧
    U.conflicts≤F*samplingReducedUpdateConflictBudget m T := by
  let B := samplingExplicitBitCap n+1
  let W := samplingAdaptiveRunCharged ed y n B e₀ F g L
  have HB := sampling_adaptive_run_charged_budget ed x y n hn e₀ hnE hY hy hRed hne hStable F T g L hL G LT
  have HL : ∀ R, W.law=some R → R.length≤T := by
    intro R WR
    exact (sampling_adaptive_run_length ed y n B e₀ F g L R
      ((sampling_adaptive_run_charged_result ed y n B e₀ F g L).symm.trans WR)).trans LT
  have Z := sampling_adaptive_finish_charged_bound y W T HL
  exact ⟨Z.1.trans (Nat.add_le_add_right HB.1 _),Z.2.le.trans HB.2⟩

#print axioms sampling_adaptive_finish_run_charged_budget
#print axioms sampling_adaptive_reduced_charged_law_grid
end FKS

