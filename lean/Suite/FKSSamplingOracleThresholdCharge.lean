import Suite.FKSSamplingOracleReachCharge
import Suite.FKSSamplingExecutableOracle
import Suite.FKSSamplingEnumerationBudget
namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
structure SamplingOracleBatch (E : Type) where
  moves : Finset (Finset E)
  ratComparisons : ℕ
  conflictChecks : ℕ

/-- Shared high/low partition and one component search per root.
Charges cover threshold comparisons and conflict queries from searches,
blockers, and one-edge insertion. -/
def samplingExplicitThresholdCharged (ed : E→Finset V) (h : E→ℚ) (τ : ℚ)
    (s t : Finset E) : SamplingOracleBatch E :=
  let a := samplingRatHigh h τ s
  let b := samplingRatHigh h τ t
  let lo := samplingRatLow h τ s
  let tags := (Finset.univ : Finset (↥a⊕↥b))
  let view (r : ↥a⊕↥b) := samplingReachSidesCharged ed a b r
  let flip (r : ↥a⊕↥b) :=
    let sides := (view r).1
    (s\(sides.1∪sides.2.biUnion (blockers ed lo)))∪sides.2
  ⟨tags.biUnion (fun r=>samplingFlipPlusOne ed (flip r)),
    s.card+t.card+s.card,
    ∑ r∈tags, ((view r).2+((view r).1.2).card*lo.card+Fintype.card E*(flip r).card)⟩

theorem sampling_explicit_threshold_charged_result (ed : E→Finset V) (h : E→ℚ)
    (τ : ℚ) (s t : Finset E) :
    (samplingExplicitThresholdCharged ed h τ s t).moves=samplingExplicitThresholdMoves ed h τ s t := by
  unfold samplingExplicitThresholdCharged samplingExplicitThresholdMoves
  apply Finset.biUnion_congr rfl
  intro root _
  simp only [sampling_reach_sides_charged_result,samplingRatFlip]

theorem sampling_explicit_threshold_charged_budget (ed : E→Finset V) (h : E→ℚ)
    (τ : ℚ) (s t : Finset E) :
    let N := Fintype.card E
    (samplingExplicitThresholdCharged ed h τ s t).ratComparisons≤3*N ∧
    (samplingExplicitThresholdCharged ed h τ s t).conflictChecks≤
      (2*N)*((2*N)^3+2*N^2) := by
  intro N
  have hs : s.card≤N := Finset.card_le_univ _
  have ht : t.card≤N := Finset.card_le_univ _
  constructor
  · change s.card+t.card+s.card≤3*N
    omega
  · let a := samplingRatHigh h τ s
    let b := samplingRatHigh h τ t
    let lo := samplingRatLow h τ s
    let tags := (Finset.univ : Finset (↥a⊕↥b))
    let view (r : ↥a⊕↥b) := samplingReachSidesCharged ed a b r
    let flip (r : ↥a⊕↥b) :=
      let sides := (view r).1
      (s\(sides.1∪sides.2.biUnion (blockers ed lo)))∪sides.2
    have ha : a.card≤s.card := Finset.card_filter_le _ _
    have hb : b.card≤t.card := Finset.card_filter_le _ _
    have hTag : tags.card≤2*N := by
      have H : tags.card=a.card+b.card := by simp [tags]
      omega
    change (∑ r∈tags,((view r).2+((view r).1.2).card*lo.card+N*(flip r).card))≤_
    calc
      _ ≤ ∑ _r∈tags,((2*N)^3+2*N^2) := by
        apply Finset.sum_le_sum
        intro r _
        have hR : (view r).2≤(2*N)^3 :=
          (sampling_reach_sides_charged_budget ed a b r).trans (Nat.pow_le_pow_left (by omega) _)
        have hL : ((view r).1.2).card*lo.card≤N*N :=
          Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
        have hF : N*(flip r).card≤N*N := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
        have H : 2*N^2=N*N+N*N := by ring
        omega
      _ = tags.card*((2*N)^3+2*N^2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hTag

def samplingExplicitInsertionRaw (E : Type) [DecidableEq E] [Fintype E] : Finset (Finset E) :=
  (Finset.range 4).biUnion (fun k=>(Finset.univ : Finset E).powersetCard k)

/-- Bound before matching filtering on the raw fixed-cardinality layers. -/
theorem sampling_explicit_insertion_raw_card :
    (samplingExplicitInsertionRaw E).card≤4*(Fintype.card E+1)^3 := by
  unfold samplingExplicitInsertionRaw
  have H := card_bounded_biUnion (Finset.range 4)
    (fun k=>(Finset.univ : Finset E).powersetCard k) ((Fintype.card E+1)^3) (by
      intro k hk
      rw [Finset.card_powersetCard,Finset.card_univ]
      have hK := Finset.mem_range.mp hk
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) k).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
  simpa only [Finset.card_range] using H

theorem sampling_explicit_insertion_raw_rank (U : Finset E) (hU : U∈samplingExplicitInsertionRaw E) :
    U.card≤3 := by
  obtain ⟨k,hk,hU⟩ := Finset.mem_biUnion.mp hU
  have H := (Finset.mem_powersetCard.mp hU).2
  have K := Finset.mem_range.mp hk
  omega

theorem sampling_explicit_insertion_filter_comparison_budget :
    (∑ U∈samplingExplicitInsertionRaw E,U.card*U.card)≤36*(Fintype.card E+1)^3 := by
  calc
    _ ≤ ∑ _U∈samplingExplicitInsertionRaw E,9 := by
      apply Finset.sum_le_sum
      intro U hU
      have H := sampling_explicit_insertion_raw_rank U hU
      exact Nat.mul_le_mul H H
    _ = (samplingExplicitInsertionRaw E).card*9 := by simp
    _ ≤ (4*(Fintype.card E+1)^3)*9 := Nat.mul_le_mul_right _
      (sampling_explicit_insertion_raw_card (E:=E))
    _ = _ := by ring

#print axioms sampling_explicit_threshold_charged_result
#print axioms sampling_explicit_threshold_charged_budget
#print axioms sampling_explicit_insertion_filter_comparison_budget
end FKS
