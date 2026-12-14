import Suite.FKSSamplingOracleCandidateCharge
import Suite.FKSSamplingOracleScoringCharge
import Suite.FKSSamplingOracleClipCharge
import Suite.FKSSamplingOracleHalvingCharge
import Suite.FKSSamplingDeterministicUpdate

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5800000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingUpdateCharged (E : Type) where
  move : Option (Finset E×ℕ)
  ratOps : ℕ
  conflictChecks : ℕ

def samplingDeficitMaterialized (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) : E→ℚ :=
  samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (samplingDeficitRat y L γ)

theorem sampling_deficit_materialized_eq (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) :
    samplingDeficitMaterialized y L γ=samplingDeficitRat y L γ :=
  sampling_gaussian_cache_eq _ (by intro e; simp) _

/-- Exact reduced update with observed scalar stages. The rational
deficits, normalized prices, clipping targets, and matching prices
are materialized before repeated reads. The charged candidate output
contains the equivalent shared-component evaluator. -/
def samplingDeterministicUpdateCharged (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (n B : ℕ) (e₀ : E) : SamplingUpdateCharged E :=
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let N := Fintype.card E
  let deficit := samplingDeficitMaterialized y L γ
  let D := (Finset.univ.image deficit).max'
    ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)
  let init := N*(L.length+3)+N^2+N+2
  if D≤γ/2 then ⟨none,init,0⟩ else
    let R := samplingSortedClipCharged y L
    let h := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>deficit e/D)
    let S := samplingExecutableOracleCharged ed h R.value
    let work := init+R.ratOps+N+S.ratOps
    if H : S.moves.Nonempty then
      let M := samplingPickBestCharged h S.moves H
      let k := samplingHalvingsCharged (κ*D/(n:ℚ)) B
      ⟨some (M.1,k.1),work+M.2+2+k.2.1,S.conflictChecks⟩
    else ⟨none,work,S.conflictChecks⟩

theorem sampling_deterministic_update_charged_result (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (n B : ℕ) (e₀ : E) :
    (samplingDeterministicUpdateCharged ed y L n B e₀).move=samplingDeterministicUpdate ed y L n B e₀ := by
  have hKeys (e : E) : e∈(Finset.univ : Finset E).sort (·≤·) := by simp
  simp only [samplingDeterministicUpdateCharged,samplingDeterministicUpdate,sampling_deficit_materialized_eq,
    sampling_gaussian_cache_eq _ hKeys,sampling_sorted_clip_charged_result,
    sampling_executable_oracle_charged_result,sampling_pick_best_charged_result,
    sampling_halvings_charged_result,samplingDeficitMaximum]
  split
  · rfl
  · split <;> rfl

def samplingOracleMoveBound (N K : ℕ) : ℕ := K+4*K*(N+1)^3+2*N*K^2*(N+1)^2

theorem sampling_executable_oracle_moves_card (ed : E→Finset V) (h : E→ℚ) (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) :
    (samplingExecutableOracleMoves ed h L).card≤samplingOracleMoveBound (Fintype.card E) L.length := by
  rw [sampling_executable_oracle_moves_exact ed h L hL]
  have H := sampling_move_enumeration_polynomial ed (fun e=>(h e:ℝ)) (actualSamplingListLaw L)
    (Fintype.card E) (fun s _=>Finset.card_le_univ s)
  refine H.trans ?_
  rw [← sampling_sparse_support_exact L hL]
  unfold samplingOracleMoveBound
  have HS := sampling_sparse_support_card L
  gcongr

def samplingReducedUpdateRatBudget (N K B : ℕ) : ℕ :=
  let P := K+N
  let M := samplingOracleMoveBound N P
  N*(K+3)+N^2+N+2+
    (N*(K+1)+N*(3*(K+N)+1))+N+
    (P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))))+
    (M*N+2*M^2+2*M)+2+2*B

def samplingReducedUpdateConflictBudget (N K : ℕ) : ℕ :=
  let P := K+N
  36*(N+1)^3+P*(4*(N+1)^3)*(3*N)+P*(P*((N+1)*((2*N)*((2*N)^3+2*N^2))))

/-- Per actual reduced iteration, the rational and conflict-query
charges are polynomial in the sparse list length and number of labels.
This excludes structural set and ordering operations on labels. -/
theorem sampling_deterministic_update_charged_budget (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (n B : ℕ) (e₀ : E)
    (hL : SamplingListProbability ed L) (hY : ∀ e,0≤y e) :
    (samplingDeterministicUpdateCharged ed y L n B e₀).ratOps≤
      samplingReducedUpdateRatBudget (Fintype.card E) L.length B ∧
    (samplingDeterministicUpdateCharged ed y L n B e₀).conflictChecks≤
      samplingReducedUpdateConflictBudget (Fintype.card E) L.length := by
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let N := Fintype.card E
  let K := L.length
  let P := K+N
  let d := samplingDeficitMaterialized y L γ
  let D := (Finset.univ.image d).max' ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)
  let R := samplingSortedClipCharged y L
  let h := samplingGaussianCache ((Finset.univ : Finset E).sort (·≤·)) (fun e=>d e/D)
  let S := samplingExecutableOracleCharged ed h R.value
  let M := samplingOracleMoveBound N P
  let init := N*(K+3)+N^2+N+2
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
  by_cases hStop : D≤γ/2
  · have H : samplingDeterministicUpdateCharged ed y L n B e₀=⟨none,init,0⟩ := by
      unfold samplingDeterministicUpdateCharged
      change (if D≤γ/2 then _ else _)=_
      rw [if_pos hStop]
    rw [H]
    change init≤samplingReducedUpdateRatBudget N K B ∧ 0≤samplingReducedUpdateConflictBudget N K
    constructor
    · dsimp only [samplingReducedUpdateRatBudget]
      have hI : init=N*(K+3)+N^2+N+2 := rfl
      rw [hI]
      omega
    · omega
  have H : samplingDeterministicUpdateCharged ed y L n B e₀ =
      if HS : S.moves.Nonempty then
        let T := samplingPickBestCharged h S.moves HS
        let J := samplingHalvingsCharged (κ*D/(n:ℚ)) B
        ⟨some (T.1,J.1),init+R.ratOps+N+S.ratOps+T.2+2+J.2.1,S.conflictChecks⟩
      else ⟨none,init+R.ratOps+N+S.ratOps,S.conflictChecks⟩ := by
    unfold samplingDeterministicUpdateCharged
    change (if D≤γ/2 then _ else _)=_
    rw [if_neg hStop]
  rw [H]
  by_cases hNZ : S.moves.Nonempty
  · rw [dif_pos hNZ]
    refine ⟨?_,hSC'⟩
    have hHalve := sampling_halvings_charged_budget (κ*D/(n:ℚ)) B
    have hScore := hS hNZ
    change init+R.ratOps+N+S.ratOps+(samplingPickBestCharged h S.moves hNZ).2+2+
      (samplingHalvingsCharged (κ*D/(n:ℚ)) B).2.1 ≤ _
    change _ ≤ init+(N*(K+1)+N*(3*(K+N)+1))+N+
      (P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))))+(M*N+2*M^2+2*M)+2+2*B
    omega
  · rw [dif_neg hNZ]
    refine ⟨?_,hSC'⟩
    change init+R.ratOps+N+S.ratOps ≤ _
    change _ ≤ init+(N*(K+1)+N*(3*(K+N)+1))+N+
      (P^2+P+N^2+3*N+2+P*(P*((N+1)*(3*N))))+(M*N+2*M^2+2*M)+2+2*B
    omega

#print axioms sampling_deterministic_update_charged_result
#print axioms sampling_deterministic_update_charged_budget
end FKS
