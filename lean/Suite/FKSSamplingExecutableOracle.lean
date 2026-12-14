import Suite.FKSSamplingExecutableComponents
import Suite.FKSSamplingExecutableSupport

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingRatHigh (h : E→ℚ) (τ : ℚ) (S : Finset E) : Finset E :=
  S.filter (fun e=>τ≤h e)

def samplingRatLow (h : E→ℚ) (τ : ℚ) (S : Finset E) : Finset E :=
  S.filter (fun e=>h e<τ)

def samplingRatThresholds (h : E→ℚ) : Finset ℚ :=
  insert ((∑ e,h e)+1) ((Finset.univ.image h).filter (fun t=>0<t))

def samplingRatFlip (ed : E→Finset V) (h : E→ℚ) (τ : ℚ) (s a b : Finset E) : Finset E :=
  (s\(a∪b.biUnion (blockers ed (samplingRatLow h τ s))))∪b

def samplingExplicitThresholdMoves (ed : E→Finset V) (h : E→ℚ) (τ : ℚ) (s t : Finset E) :
    Finset (Finset E) :=
  let a := samplingRatHigh h τ s
  let b := samplingRatHigh h τ t
  (Finset.univ : Finset (↥a⊕↥b)).biUnion (fun root=>
    samplingFlipPlusOne ed (samplingRatFlip ed h τ s
      (samplingReachLeft ed a b root) (samplingReachRight ed a b root)))

def samplingInsertionMatchingDecidable (ed : E→Finset V) (U : Finset E) :
    Decidable (Matching ed U) := by
  unfold Matching
  infer_instance

def samplingExplicitInsertionChoices (ed : E→Finset V) : Finset (Finset E) :=
  @Finset.filter _ (Matching ed) (samplingInsertionMatchingDecidable ed)
    ((Finset.range 4).biUnion (fun k=>(Finset.univ : Finset E).powersetCard k))

def samplingExecutableOracleMoves (ed : E→Finset V) (h : E→ℚ) (L : List (SamplingAtom E)) :
    Finset (Finset E) :=
  let S := samplingSparseSupport L
  S ∪ (S.biUnion (fun s=>(samplingExplicitInsertionChoices ed).image (insertionMove ed s))) ∪
    (S.biUnion (fun s=>S.biUnion (fun t=>(samplingRatThresholds h).biUnion
      (fun τ=>samplingExplicitThresholdMoves ed h τ s t))))

theorem sampling_rat_high_eq (h : E→ℚ) (τ : ℚ) (S : Finset E) :
    samplingRatHigh h τ S=priceHigh (fun e=>(h e:ℝ)) τ S := by
  classical
  unfold samplingRatHigh priceHigh
  exact Finset.filter_congr fun e _=>Rat.cast_le.symm

theorem sampling_rat_low_eq (h : E→ℚ) (τ : ℚ) (S : Finset E) :
    samplingRatLow h τ S=priceLow (fun e=>(h e:ℝ)) τ S := by
  classical
  unfold samplingRatLow priceLow
  exact Finset.filter_congr fun e _=>Rat.cast_lt.symm

theorem sampling_rat_thresholds_eq (h : E→ℚ) :
    (samplingRatThresholds h).image (fun t:ℚ=>(t:ℝ))=samplingThresholds (fun e=>(h e:ℝ)) := by
  classical
  unfold samplingRatThresholds samplingThresholds
  rw [Finset.image_insert]
  have h1 : (((∑ e,h e)+1:ℚ):ℝ)=(∑ e,(h e:ℝ))+1 := by push_cast; rfl
  rw [h1]
  congr 1
  ext t
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,⟨⟨e,rfl⟩,hq⟩,rfl⟩
    exact ⟨⟨e,rfl⟩,by exact_mod_cast hq⟩
  · rintro ⟨⟨e,rfl⟩,h⟩
    exact ⟨_,⟨⟨e,rfl⟩,by exact_mod_cast h⟩,rfl⟩

theorem sampling_explicit_threshold_moves_exact (ed : E→Finset V) (h : E→ℚ) (τ : ℚ) (s t : Finset E) :
    samplingExplicitThresholdMoves ed h τ s t=flipsAtSamplingThreshold ed (fun e=>(h e:ℝ)) τ s t := by
  classical
  unfold samplingExplicitThresholdMoves flipsAtSamplingThreshold samplingComponentFlip
  rw [← sampling_rat_high_eq,← sampling_rat_high_eq]
  let a := samplingRatHigh h τ s
  let b := samplingRatHigh h τ t
  have HF (root : ↥a⊕↥b) :
      samplingRatFlip ed h τ s (samplingReachLeft ed a b root) (samplingReachRight ed a b root)=
      samplingFlip ed (fun e=>(h e:ℝ)) τ s
        (leftMatchingComponent ed a b (linkComponentMk ed a b root))
        (rightMatchingComponent ed a b (linkComponentMk ed a b root)) := by
    rw [sampling_executable_left_exact,sampling_executable_right_exact]
    unfold samplingRatFlip samplingFlip samplingRemovedLow
    rw [sampling_rat_low_eq]
  ext m
  simp only [Finset.mem_biUnion,listedMatchingComponents,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨linkComponentMk ed a b i,⟨i,rfl⟩,(HF i) ▸ hi⟩
  · rintro ⟨C,⟨i,rfl⟩,hi⟩
    exact ⟨i,(HF i).symm ▸ hi⟩

theorem sampling_executable_insertions_exact (ed : E→Finset V) :
    samplingExplicitInsertionChoices ed=samplingInsertionChoices ed := by
  classical
  ext u
  simp only [samplingExplicitInsertionChoices,samplingInsertionChoices,Finset.mem_filter]

/-- The rational executable support and bounded tagged-graph traversal
produce exactly the mathematically validated move set. -/
theorem sampling_executable_oracle_moves_exact (ed : E→Finset V) (h : E→ℚ)
    (L : List (SamplingAtom E)) (hL : ∀ p∈L,0≤p.1) :
    samplingExecutableOracleMoves ed h L=samplingMoveEnumeration ed (fun e=>(h e:ℝ)) (actualSamplingListLaw L) := by
  classical
  unfold samplingExecutableOracleMoves samplingMoveEnumeration
  rw [sampling_sparse_support_exact _ hL,sampling_executable_insertions_exact]
  simp_rw [sampling_explicit_threshold_moves_exact]
  apply congrArg (fun x=>_∪x)
  apply Finset.biUnion_congr rfl
  intro s _
  apply Finset.biUnion_congr rfl
  intro t _
  rw [← sampling_rat_thresholds_eq]
  ext M
  simp only [Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨τ,hτ,hM⟩
    exact ⟨(τ:ℝ),⟨τ,hτ,rfl⟩,hM⟩
  · rintro ⟨t,⟨τ,hτ,rfl⟩,hM⟩
    exact ⟨τ,hτ,hM⟩
end

#print axioms sampling_executable_oracle_moves_exact
end FKS
