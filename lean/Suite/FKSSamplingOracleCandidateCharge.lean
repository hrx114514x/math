import Suite.FKSSamplingOracleThresholdCharge

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_rat_thresholds_card_executable (h : E→ℚ) :
    (samplingRatThresholds h).card≤Fintype.card E+1 := by
  unfold samplingRatThresholds
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)) 1)

structure SamplingOracleChargedOutput (E : Type) where
  moves : Finset (Finset E)
  ratOps : ℕ
  conflictChecks : ℕ

/-- Observer/charge on the actual sparse candidate algorithm, with
shared partitions and component searches. Pair/subset structural set
operations are not rational operations. Rational charge includes
threshold construction, filtering and even conservative rational
equality scans during support/threshold deduplication. -/
def samplingExecutableOracleCharged (ed : E→Finset V) (h : E→ℚ) (L : List (SamplingAtom E)) :
    SamplingOracleChargedOutput E :=
  let S := samplingSparseSupport L
  let T := samplingRatThresholds h
  let I := samplingExplicitInsertionChoices ed
  let N := Fintype.card E
  let batches s t τ := samplingExplicitThresholdCharged ed h τ s t
  ⟨S ∪ (S.biUnion (fun s=>I.image (insertionMove ed s))) ∪
      (S.biUnion (fun s=>S.biUnion (fun t=>T.biUnion (fun τ=>(batches s t τ).moves)))),
    L.length^2+L.length+N^2+3*N+2+
      (∑ s∈S,∑ t∈S,∑ τ∈T,(batches s t τ).ratComparisons),
    (∑ U∈samplingExplicitInsertionRaw E,U.card*U.card)+
      S.card*I.card*(3*N)+(∑ s∈S,∑ t∈S,∑ τ∈T,(batches s t τ).conflictChecks)⟩

theorem sampling_executable_oracle_charged_result (ed : E→Finset V) (h : E→ℚ)
    (L : List (SamplingAtom E)) :
    (samplingExecutableOracleCharged ed h L).moves=samplingExecutableOracleMoves ed h L := by
  simp only [samplingExecutableOracleCharged,samplingExecutableOracleMoves,
    sampling_explicit_threshold_charged_result]

private theorem sum_triple_bound {S T : Type} [DecidableEq S] [DecidableEq T]
    (U : Finset S) (W : Finset T) (f : S→S→T→ℕ) (C : ℕ)
    (h : ∀ a∈U,∀ b∈U,∀ u∈W,f a b u≤C) :
    (∑ a∈U,∑ b∈U,∑ u∈W,f a b u)≤U.card*(U.card*(W.card*C)) := by
  calc
    _ ≤ ∑ a∈U,∑ b∈U,∑ _u∈W,C := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum (h a ha b hb)
    _ = _ := by simp

/-- Exact polynomial candidate generator budget as a function of
ambient label count and the actual sparse matching list length. -/
theorem sampling_executable_oracle_charged_budget (ed : E→Finset V) (h : E→ℚ)
    (L : List (SamplingAtom E)) :
    let N := Fintype.card E
    let K := L.length
    (samplingExecutableOracleCharged ed h L).ratOps≤
      K^2+K+N^2+3*N+2+K*(K*((N+1)*(3*N))) ∧
    (samplingExecutableOracleCharged ed h L).conflictChecks≤
      36*(N+1)^3+K*(4*(N+1)^3)*(3*N)+
        K*(K*((N+1)*((2*N)*((2*N)^3+2*N^2)))) := by
  intro N K
  let S := samplingSparseSupport L
  let T := samplingRatThresholds h
  let I := samplingExplicitInsertionChoices ed
  have hS : S.card≤K := sampling_sparse_support_card L
  have hT : T.card≤N+1 := sampling_rat_thresholds_card_executable h
  have hI : I.card≤4*(N+1)^3 := by
    simpa [I,sampling_executable_insertions_exact] using sampling_insertion_choices_card ed
  have H (C : ℕ) (f : Finset E→Finset E→ℚ→ℕ)
      (hf : ∀ s∈S,∀ t∈S,∀ τ∈T,f s t τ≤C) :
      (∑ s∈S,∑ t∈S,∑ τ∈T,f s t τ)≤K*(K*((N+1)*C)) :=
    (sum_triple_bound S T f C hf).trans
      (Nat.mul_le_mul hS (Nat.mul_le_mul hS (Nat.mul_le_mul_right _ hT)))
  constructor
  · apply Nat.add_le_add_left
    exact H _ _ (fun s _ t _ τ _=>(sampling_explicit_threshold_charged_budget ed h τ s t).1)
  · apply Nat.add_le_add
    · exact Nat.add_le_add (sampling_explicit_insertion_filter_comparison_budget (E:=E))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hI))
    · exact H _ _ (fun s _ t _ τ _=>(sampling_explicit_threshold_charged_budget ed h τ s t).2)

#print axioms sampling_executable_oracle_charged_result
#print axioms sampling_executable_oracle_charged_budget
end FKS
