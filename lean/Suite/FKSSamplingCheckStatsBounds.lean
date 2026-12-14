import Suite.FKSSamplingActualMarkMeans

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_actual_stats_nu (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (p : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ) :
    (samplingActualMeanMarkStats ed h τ σ ℓ p Bad off).nu=samplingMeanNontrivialNu ed h τ p := by
  classical
  unfold samplingActualMeanMarkStats samplingMeanNontrivialNu
  dsimp only [samplingActualPairMarkStats]
  congr 1
  funext s t
  unfold actualNontrivialComponents samplingLedgerL
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  have he : (3:ℝ) ≤ (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card ↔
      3 ≤ (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card := by norm_cast
  simp only [he]

theorem sampling_actual_stats_dirty (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (p : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ) :
    (samplingActualMeanMarkStats ed h τ σ ℓ p Bad off).dirty=
      independentMean p (fun s t=>((actualDirtyComponents ed h τ σ Bad s t).card:ℝ)) := by
  classical
  unfold samplingActualMeanMarkStats
  dsimp only [samplingActualPairMarkStats]
  congr 1
  funext s t
  dsimp only
  unfold samplingLedgerD₀
  let I := listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)
  let D := actualDirtyComponents ed h τ σ Bad s t
  have HD : I.filter (fun C=>C∈D)=D := by
    ext C
    exact ⟨fun H=>(Finset.mem_filter.mp H).2,
      fun H=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,H⟩⟩
  calc
    _ = ∑ C∈I, if C∈D then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases H : C∈D <;> simp [D] at H ⊢ <;> simp [H]
    _ = ((I.filter (fun C=>C∈D)).card:ℝ) := Finset.sum_boole (fun C=>C∈D) I
    _ = _ := congrArg (fun Q=> (Q.card:ℝ)) HD

theorem sampling_actual_stats_boundary (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (p : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ)
    (hp : ∀ m,0 ≤ p m) :
    (samplingActualMeanMarkStats ed h τ σ ℓ p Bad off).boundary ≤ 
      independentMean p (fun s t=>samplingActualBoundaryNumber ed h τ σ s t (off s t) ℓ) := by
  classical
  unfold samplingActualMeanMarkStats
  dsimp only [samplingActualPairMarkStats]
  apply sampling_independent_mean_mono p hp
  intro s t
  dsimp only
  unfold samplingLedgerD₁ samplingActualBoundaryNumber
  let I := listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)
  let F (C : highComponentType ed h τ s t) :=
    C∉actualDirtyComponents ed h τ σ Bad s t ∧ samplingSmallBoundary ed h τ σ ℓ s t (off s t) C
  calc
    _ = ∑ C∈I,if F C then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases H : F C <;> simp only [F] at H ⊢ <;> simp [H]
    _ = ((I.filter F).card:ℝ) := Finset.sum_boole F I
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro C HC
      obtain ⟨hI,_,hBig,_,hIn⟩ := Finset.mem_filter.mp HC
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI,hBig⟩,hIn⟩

theorem sampling_mark_stats_nonnegative (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (p : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ)
    (hp : ∀ m,0 ≤ p m) :
    let Z := samplingActualMeanMarkStats ed h τ σ ℓ p Bad off
    0 ≤ Z.regular ∧ 0 ≤ Z.dirtyLarge ∧ 0 ≤ Z.single ∧ 0 ≤ Z.dirty ∧ 0 ≤ Z.boundary := by
  classical
  intro Z
  have hNN (F : Finset E → Finset E → ℝ) (hF : ∀ s t,0 ≤ F s t) : 0 ≤ independentMean p F := by
    unfold independentMean
    exact Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun t _=>
      mul_nonneg (mul_nonneg (hp s) (hp t)) (hF s t)))
  have hNu (s t : Finset E) (C : highComponentType ed h τ s t)
      (hV : (3:ℝ) ≤ (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card) :
      0 ≤ twowayHighNu ed h τ s t C := by
    have HH : 3 ≤ (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card := by exact_mod_cast hV
    have H := (component_nontrivial_count_comparison ed (priceHigh h τ s) (priceHigh h τ t) C HH).2
    exact (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans H
  dsimp only [Z,samplingActualMeanMarkStats,samplingActualPairMarkStats]
  refine ⟨hNN _ ?_,hNN _ ?_,hNN _ ?_,hNN _ ?_,hNN _ ?_⟩
  · intro s t
    apply Finset.sum_nonneg
    intro C _
    unfold samplingLedgerP
    split_ifs with H
    · exact hNu s t C H.1
    · exact le_rfl
  · intro s t
    apply Finset.sum_nonneg
    intro C _
    unfold samplingLedgerP₀
    split_ifs with H
    · exact hNu s t C H.1
    · exact le_rfl
  · intro s t
    exact Finset.sum_nonneg (fun C _=>by unfold samplingLedgerJ; split_ifs <;> norm_num)
  · intro s t
    exact Finset.sum_nonneg (fun C _=>by unfold samplingLedgerD₀; split_ifs <;> norm_num)
  · intro s t
    exact Finset.sum_nonneg (fun C _=>by unfold samplingLedgerD₁; split_ifs <;> norm_num)

#print axioms sampling_actual_stats_nu
#print axioms sampling_actual_stats_dirty
#print axioms sampling_actual_stats_boundary
#print axioms sampling_mark_stats_nonnegative
end
end FKS
