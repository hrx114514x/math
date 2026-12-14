import Suite.FKSSamplingActualMarkStats

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2450000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_independent_mean_mono (P : Finset E → ℝ) (hp : ∀ s,0 ≤ P s)
    (F G : Finset E → Finset E → ℝ) (h : ∀ s t,F s t ≤ G s t) :
    independentMean P F ≤ independentMean P G := by
  unfold independentMean
  exact Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun t _=>
    mul_le_mul_of_nonneg_left (h s t) (mul_nonneg (hp s) (hp t))))

theorem sampling_mean_supported_class_count (P : Finset E → ℝ) (hp : ∀ s,0 ≤ P s)
    (I : Finset E → Finset E → Type) [∀ s t,DecidableEq (I s t)]
    (F : ∀ s t,Finset (I s t)) (H : ∀ s t,I s t → Prop) :
    independentMean P (fun s t=>(((F s t).filter (fun C=>0<P s∧0<P t∧H s t C)).card:ℝ))=
      independentMean P (fun s t=>∑ C∈F s t, if H s t C then (1:ℝ) else 0) := by
  classical
  unfold independentMean
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hS : 0<P s
  · by_cases hT : 0<P t
    · simp only [hS,hT,true_and,Finset.sum_boole]
    · simp [le_antisymm (le_of_not_gt hT) (hp t)]
  · simp [le_antisymm (le_of_not_gt hS) (hp s)]

def samplingActualMeanMarkStats (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ) :
    ActualSamplingMarkStats :=
  let S (s t : Finset E) := samplingActualPairMarkStats ed h τ σ ℓ Bad s t (off s t)
  ⟨independentMean P (fun s t=>(S s t).regular),independentMean P (fun s t=>(S s t).dirtyLarge),
    independentMean P (fun s t=>(S s t).stars),independentMean P (fun s t=>(S s t).paths),
    independentMean P (fun s t=>(S s t).single),independentMean P (fun s t=>(S s t).dirty),
    independentMean P (fun s t=>(S s t).boundary),independentMean P (fun s t=>(S s t).nu)⟩

/-- The two actual mark inequalities and actual ν decomposition. No
independent selection of marks and no presumed geometric mark supply
are used. The declared factor two removes a symmetry assumption. -/
theorem sampling_actual_mark_means (ed : E → Finset V) (h x : E → ℝ) (τ σ ℓ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop) (off : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ)
    (hP : Law ed P) (hτ : 0<τ) (hσ : σ<1/5) (hh : ∀ i,0 ≤ h i) (hne : ∀ i,(ed i).Nonempty)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ)
    (hxp : ∀ e,0<x e) (hInj : Function.Injective ed) (hRanks : ∀ e,2 ≤ (ed e).card)
    (hFeas : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j ≤ x j)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    let Z := samplingActualMeanMarkStats ed h τ σ ℓ P Bad off
    Z.stars/42 ≤ 6*(Z.regular+Z.dirtyLarge)+4*Z.single+4*Z.dirty+12*Z.boundary ∧
    Z.paths/3 ≤ 6*(Z.regular+Z.dirtyLarge)+8*Z.stars+4*Z.dirty+12*Z.boundary ∧
    Z.nu ≤ Z.regular+Z.dirtyLarge+2*Z.stars+4*Z.paths+12*Z.boundary := by
  classical
  let S (s t : Finset E) := samplingActualPairMarkStats ed h τ σ ℓ Bad s t (off s t)
  let Z := samplingActualMeanMarkStats ed h τ σ ℓ P Bad off
  let I (s t : Finset E) := listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)
  let X4 (s t : Finset E) (C : highComponentType ed h τ s t) : Prop :=
    C∉actualDirtyComponents ed h τ σ Bad s t ∧ ¬samplingSmallBoundary ed h τ σ ℓ s t (off s t) C ∧
      SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C
  let X6 (s t : Finset E) (C : highComponentType ed h τ s t) : Prop :=
    C∉actualDirtyComponents ed h τ σ Bad s t ∧ ¬samplingSmallBoundary ed h τ σ ℓ s t (off s t) C ∧
      SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C
  let B4 (s t : Finset E) := (I s t).filter (fun C=>0<P s∧0<P t∧X4 s t C)
  let B6 (s t : Finset E) := (I s t).filter (fun C=>0<P s∧0<P t∧X6 s t C)
  let V4 (s t : Finset E) : ℝ := ∑ C∈samplingActualQualified4 ed h τ σ Bad s t,
    ((actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)
  let V6 (s t : Finset E) : ℝ := ∑ C∈samplingActualQualified6 ed h τ σ Bad s t,
    ((actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)
  have h4 (s t : Finset E) (C : highComponentType ed h τ s t) (H : C∈B4 s t) :
      1/42 ≤ sampleBadMass P (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C) := by
    obtain ⟨hs,ht,hH,hBd,hShape⟩ := (Finset.mem_filter.mp H).2
    exact sampling_actual_B4_eligible_probability ed h x τ σ P Bad s t C hShape hH hs ht hP
      hτ hσ hh hne hFeas hMarg hTest
  have h6 (s t : Finset E) (C : highComponentType ed h τ s t) (H : C∈B6 s t) :
      1/3 ≤ sampleBadMass P (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C) := by
    obtain ⟨hs,ht,hH,hBd,hShape⟩ := (Finset.mem_filter.mp H).2
    exact sampling_actual_B6_eligible_probability ed h x τ σ P Bad s t C hShape hH hs ht hP
      hτ hσ hh hne hx hxp hInj hRanks hFeas hMarg hTest
  have HB4 : independentMean P (fun s t=>((B4 s t).card:ℝ))=Z.stars := by
    change independentMean P (fun s t=>((B4 s t).card:ℝ))=
      independentMean P (fun s t=>∑ C∈I s t,samplingLedgerB
        (C∈actualDirtyComponents ed h τ σ Bad s t) (samplingSmallBoundary ed h τ σ ℓ s t (off s t) C)
        (SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C)) 
    have HE : independentMean P (fun s t=>((B4 s t).card:ℝ))=
        independentMean P (fun s t=>∑ C∈I s t,if X4 s t C then (1:ℝ) else 0) := by
      unfold independentMean
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases hs : 0<P s
      · by_cases ht : 0<P t
        · apply congrArg (fun z : ℝ=>P s*P t*z)
          dsimp only
          rw [Finset.sum_boole]
          have HC : B4 s t=(I s t).filter (X4 s t) := by
            ext C
            simp only [B4,Finset.mem_filter,hs,ht,true_and]
          rw [HC]
        · rw [show P t=0 from le_antisymm (le_of_not_gt ht) (hP.1 t),mul_zero,zero_mul,zero_mul]
      · rw [show P s=0 from le_antisymm (le_of_not_gt hs) (hP.1 s),zero_mul,zero_mul,zero_mul]
    rw [HE]
    apply congrArg (independentMean P)
    funext s t
    apply Finset.sum_congr rfl
    intro C _
    unfold X4 samplingLedgerB
    split_ifs <;> rfl
  have HB6 : independentMean P (fun s t=>((B6 s t).card:ℝ))=Z.paths := by
    change independentMean P (fun s t=>((B6 s t).card:ℝ))=
      independentMean P (fun s t=>∑ C∈I s t,samplingLedgerA
        (C∈actualDirtyComponents ed h τ σ Bad s t) (samplingSmallBoundary ed h τ σ ℓ s t (off s t) C)
        (SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C)) 
    have HE : independentMean P (fun s t=>((B6 s t).card:ℝ))=
        independentMean P (fun s t=>∑ C∈I s t,if X6 s t C then (1:ℝ) else 0) := by
      unfold independentMean
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases hs : 0<P s
      · by_cases ht : 0<P t
        · apply congrArg (fun z : ℝ=>P s*P t*z)
          dsimp only
          rw [Finset.sum_boole]
          have HC : B6 s t=(I s t).filter (X6 s t) := by
            ext C
            simp only [B6,Finset.mem_filter,hs,ht,true_and]
          rw [HC]
        · rw [show P t=0 from le_antisymm (le_of_not_gt ht) (hP.1 t),mul_zero,zero_mul,zero_mul]
      · rw [show P s=0 from le_antisymm (le_of_not_gt hs) (hP.1 s),zero_mul,zero_mul,zero_mul]
    rw [HE]
    apply congrArg (independentMean P)
    funext s t
    apply Finset.sum_congr rfl
    intro C _
    unfold X6 samplingLedgerA
    split_ifs <;> rfl
  have HV4 := actual_sampling_existential_mark_transfer ed h τ P hP.1 hP.2.1
    B4 (samplingActualQualified4 ed h τ σ Bad) (1/42) h4
  have HV6 := actual_sampling_existential_mark_transfer ed h τ P hP.1 hP.2.1
    B6 (samplingActualQualified6 ed h τ σ Bad) (1/3) h6
  rw [HB4] at HV4
  rw [HB6] at HV6
  have HC (s t : Finset E) := sampling_actual_ledger_pair ed h τ σ ℓ Bad s t (off s t)
  have HV4' : independentMean P V4 ≤ 3*(Z.regular+Z.dirtyLarge)+2*Z.single+2*Z.dirty+6*Z.boundary := by
    have H := sampling_independent_mean_mono P hP.1 V4 _ (fun s t=>(HC s t).1)
    simp only [sample_mean_add,sample_mean_scale] at H
    exact H
  have HV6' : independentMean P V6 ≤ 3*(Z.regular+Z.dirtyLarge)+4*Z.stars+2*Z.dirty+6*Z.boundary := by
    have H := sampling_independent_mean_mono P hP.1 V6 _ (fun s t=>(HC s t).2.1)
    simp only [sample_mean_add,sample_mean_scale] at H
    exact H
  have HL : Z.nu ≤ Z.regular+Z.dirtyLarge+2*Z.stars+4*Z.paths+12*Z.boundary := by
    have H := sampling_independent_mean_mono P hP.1 (fun s t=>(S s t).nu) _ (fun s t=>(HC s t).2.2)
    simp only [sample_mean_add,sample_mean_scale] at H
    exact H
  change Z.stars/42 ≤ _ ∧ Z.paths/3 ≤ _ ∧ _
  exact ⟨by linarith only [HV4,HV4'],by linarith only [HV6,HV6'],HL⟩

#print axioms sampling_actual_mark_means
end
end FKS
