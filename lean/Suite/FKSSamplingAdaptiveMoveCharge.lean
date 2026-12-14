import Suite.FKSSamplingAdaptiveStep

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingAdaptiveMoveCharge (E : Type) where
  move : Option (Finset E)
  scalars : ℕ
  conflicts : ℕ

def samplingAdaptiveMoveCharged (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (g : ℚ) (e₀ : E) : SamplingAdaptiveMoveCharge E :=
  let N := Fintype.card E
  let Df := samplingDeficitMaterialized y L g
  let D := (Finset.univ.image Df).max' ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)
  let h := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>Df e/D)
  let R := samplingSortedClipCharged y L
  let S := samplingExecutableOracleCharged ed h R.value
  let s := N*(L.length+3)+N^2+2*N+R.ratOps+S.ratOps
  if H : S.moves.Nonempty then
    let M := samplingPickBestCharged h S.moves H
    ⟨some M.1,s+M.2,S.conflictChecks⟩
  else ⟨none,s,S.conflictChecks⟩

theorem sampling_adaptive_move_charged_result (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (g : ℚ) (e₀ : E) :
    (samplingAdaptiveMoveCharged ed y L g e₀).move=samplingAdaptiveSelectedMove ed y L g e₀ := by
  have hKeys (e : E) : e∈(Finset.univ : Finset E).sort (·≤·) := by simp
  simp only [samplingAdaptiveMoveCharged,samplingAdaptiveSelectedMove,sampling_deficit_materialized_eq,
    sampling_gaussian_cache_eq _ hKeys,sampling_sorted_clip_charged_result,
    sampling_executable_oracle_charged_result,sampling_pick_best_charged_result,samplingDeficitMaximum]
  split <;> rfl

theorem sampling_adaptive_move_charged_budget (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (g : ℚ) (e₀ : E)
    (hL : SamplingListProbability ed L) (hY : ∀ e,0≤y e) :
    (samplingAdaptiveMoveCharged ed y L g e₀).scalars≤
      samplingReducedUpdateRatBudget (Fintype.card E) L.length 0 ∧
    (samplingAdaptiveMoveCharged ed y L g e₀).conflicts≤
      samplingReducedUpdateConflictBudget (Fintype.card E) L.length := by
  let N := Fintype.card E
  let K := L.length
  let P := K+N
  let df := samplingDeficitMaterialized y L g
  let D := (Finset.univ.image df).max' ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)
  let R := samplingSortedClipCharged y L
  let h := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>df e/D)
  let S := samplingExecutableOracleCharged ed h R.value
  let M := samplingOracleMoveBound N P
  let init := N*(K+3)+N^2+2*N
  have hr : R.ratOps≤N*(K+1)+N*(3*(K+N)+1) := sampling_sorted_clip_charged_budget y L
  obtain ⟨hRC,_,_,hLen⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 hY
  have hRL : R.value.length≤P := by
    unfold R
    rw [sampling_sorted_clip_charged_result]
    exact hLen
  have hRV : ∀ a∈R.value,0≤a.1 := by
    intro a ha
    unfold R at ha
    rw [sampling_sorted_clip_charged_result] at ha
    exact (hRC a ha).1
  obtain ⟨hSR,hSC⟩ := sampling_executable_oracle_charged_budget ed h R.value
  have hSR' : S.ratOps≤P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))) := hSR.trans (by gcongr)
  have hSC' : S.conflictChecks≤samplingReducedUpdateConflictBudget N K := by
    apply hSC.trans
    change 36*(N+1)^3+R.value.length*(4*(N+1)^3)*(3*N)+
        R.value.length*(R.value.length*((N+1)*((2*N)*((2*N)^3+2*N^2)))) ≤
      36*(N+1)^3+P*(4*(N+1)^3)*(3*N)+P*(P*((N+1)*((2*N)*((2*N)^3+2*N^2))))
    gcongr
  have hSize : S.moves.card≤M := by
    unfold S
    rw [sampling_executable_oracle_charged_result]
    exact (sampling_executable_oracle_moves_card ed h R.value hRV).trans (by unfold M samplingOracleMoveBound; gcongr)
  have hS (H : S.moves.Nonempty) :
      (samplingPickBestCharged h S.moves H).2≤M*N+2*M^2+2*M :=
    (sampling_pick_best_charged_budget _ _ H).trans (by gcongr)
  let work := init+R.ratOps+S.ratOps
  have X : samplingAdaptiveMoveCharged ed y L g e₀ =
      if HS : S.moves.Nonempty then
        let T := samplingPickBestCharged h S.moves HS
        ⟨some T.1,work+T.2,S.conflictChecks⟩
      else ⟨none,work,S.conflictChecks⟩ := rfl
  rw [X]
  by_cases hNZ : S.moves.Nonempty
  · rw [dif_pos hNZ]
    refine ⟨?_,hSC'⟩
    have hScore := hS hNZ
    change init+R.ratOps+S.ratOps+(samplingPickBestCharged h S.moves hNZ).2 ≤ _
    change _ ≤ N*(K+3)+N^2+N+2+(N*(K+1)+N*(3*(K+N)+1))+N+
      (P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))))+(M*N+2*M^2+2*M)+2+2*0
    have II : init=N*(K+3)+N^2+2*N := rfl
    omega
  · rw [dif_neg hNZ]
    refine ⟨?_,hSC'⟩
    change init+R.ratOps+S.ratOps≤_
    change _ ≤ N*(K+3)+N^2+N+2+(N*(K+1)+N*(3*(K+N)+1))+N+
      (P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))))+(M*N+2*M^2+2*M)+2+2*0
    have II : init=N*(K+3)+N^2+2*N := rfl
    omega

#print axioms sampling_adaptive_move_charged_result
#print axioms sampling_adaptive_move_charged_budget
end FKS

