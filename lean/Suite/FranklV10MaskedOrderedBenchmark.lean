import Suite.FranklV10MaskedBernoulliProduct

namespace FranklV10MaskedOrderedBenchmark
open Finset Function FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCurveOptimizer
open FranklV10MaskedOrderInvariance FranklV10MaskedThresholdProcess FranklV10MaskedInfoLocal
open FranklV10MaskedJointChain FranklV10MaskedObsChain FranklV10MaskedSubsetDeficit FranklV10MaskedWorld
open FranklV10MaskedFixedThresholdBound FranklV10MaskedBernoulliProduct
noncomputable section
variable {V : Type*}

def permWords {n : ℕ} (Y : Words V) (e : Fin n≃Fin n) : Words V :=
  ⟨Y.support,Y.mass,permBits e Y.bit,Y.nn,Y.prob⟩

def subsetIndexEquiv {n : ℕ} (e : Fin n≃Fin n) (S : Finset (Fin n)) :
    {i : Fin n // i∈S} ≃ {i : Fin n // i∈S.image e} :=
  Equiv.ofBijective (fun i => ⟨e i.1,mem_image_of_mem _ i.2⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro j
      rcases mem_image.mp j.2 with ⟨i,hi,h⟩
      exact ⟨⟨i,hi⟩,Subtype.ext h⟩)

theorem subsetCorrelation_perm {n : ℕ} (Y : Words V) (e : Fin n≃Fin n) (S : Finset (Fin n)) :
    subsetTotalCorrelation Y.support Y.mass (fun (w : V) (i : Fin n) => permBits e Y.bit w i) S =
      subsetTotalCorrelation Y.support Y.mass (fun (w : V) (i : Fin n) => Y.bit w i) (S.image e) := by
  let eS := subsetIndexEquiv e S
  let code : ({i : Fin n // i∈S.image e}→Bool)≃({i : Fin n // i∈S}→Bool) :=
    ⟨fun g => g ∘ eS,fun g => g ∘ eS.symm,fun g => by funext i; simp,
      fun g => by funext i; simp⟩
  have he := observation_entropy_equiv Y.support Y.mass
    (viewSubset (S.image e) (fun (w : V) (i : Fin n) => Y.bit w i)) code
  have hm : viewSubset S (fun (v : V) (i : Fin n) => permBits e Y.bit v i) =
      code ∘ viewSubset (S.image e) (fun (w : V) (i : Fin n) => Y.bit w i) := by
    funext w i
    exact permBits_fin e Y.bit w i.1
  unfold subsetTotalCorrelation
  rw [hm,he]
  congr 1
  simp_rw [permBits_fin]
  symm
  exact sum_image (fun _ _ _ _ h => e.injective h)

def thresholdSchedule {n : ℕ} (e : Fin n≃Fin n) (b : Fin n→ℝ) (k : ℕ) : ℝ :=
  if hk : k<n then b (e ⟨k,hk⟩) else 0

theorem thresholdSchedule_fin {n : ℕ} (e : Fin n≃Fin n) (b : Fin n→ℝ) (k : Fin n) :
    thresholdSchedule e b k=b (e k) := by
  unfold thresholdSchedule
  rw [dif_pos k.isLt]

/-- The actual independent benchmark deficit is invariant under
changing the chronological order of site labels, with thresholds
attached to the original labels. -/
theorem comparison_deficit_ordered (Y : Words V) {n : ℕ} (e : Fin n≃Fin n) (b : Fin n→ℝ) :
    comparisonDeficit (permWords Y e) (thresholdSchedule e b) n =
      ∑ v : Binary n,(∏ i : Fin n,bernoulliMass (b i) (v i))*
        subsetTotalCorrelation Y.support Y.mass (fun (w : V) (j : Fin n) => Y.bit w j)
          (univ.filter (fun i => v i=true)) := by
  rw [comparison_deficit_product]
  symm
  apply Fintype.sum_equiv (permWord e)
  intro v
  have hmask : (Finset.univ.filter (fun i => (permWord e v) i=true)).image e =
      Finset.univ.filter (fun i => v i=true) := by
    ext j
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,hei⟩
      change v (e i)=true at hi
      rwa [hei] at hi
    · intro hj
      exact ⟨e.symm j,by change v (e (e.symm j))=true; simpa using hj,e.apply_symm_apply j⟩
  have hb (i : Fin n) : thresholdSchedule e b i=b (e i) := thresholdSchedule_fin e b i
  change (_ * _) = (_ * subsetTotalCorrelation Y.support Y.mass
    (fun (w : V) (i : Fin n) => permBits e Y.bit w i) _)
  rw [subsetCorrelation_perm Y e,hmask]
  congr 1
  simp_rw [hb]
  exact (Fintype.prod_equiv e (fun i => bernoulliMass (b (e i)) (v (e i)))
    (fun j => bernoulliMass (b j) (v j)) (fun _ => rfl)).symm

end
end FranklV10MaskedOrderedBenchmark
#print axioms FranklV10MaskedOrderedBenchmark.comparison_deficit_ordered
