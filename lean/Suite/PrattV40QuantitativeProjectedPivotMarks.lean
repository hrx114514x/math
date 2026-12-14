import Suite.PrattV40QuantitativeActualEarlierPairTable
import Suite.PrattV40QuantitativeExtraMarkEarlierGroups

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceLocalToGlobalPrime (n k i : ℕ) (hi : i < k)
    (p : sourceTargetPrimeInterval n i) : sourceTargetPrimeUnion n k :=
  ⟨p.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,p.property⟩⟩

def sourceLocalOrderedPrimePairs (T : Finset ℕ) : Finset (T×T) :=
  Finset.univ.filter (fun e => e.1.val < e.2.val)

theorem sourceLocalOrderedPrimePairs_distinct (T : Finset ℕ) (e : T×T)
    (he : e ∈ sourceLocalOrderedPrimePairs T) : e.1 ≠ e.2 := by
  have h := (Finset.mem_filter.mp he).2
  exact fun x => h.ne (congrArg Subtype.val x)

def sourceLocalPairToGlobal (n k i : ℕ) (hi : i < k) (e : sourceTargetPrimeInterval n i × sourceTargetPrimeInterval n i)
    (he : e.1 ≠ e.2) : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k) :=
  ⟨(e.1.val,e.2.val),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(sourceLocalToGlobalPrime n k i hi e.1).property,(sourceLocalToGlobalPrime n k i hi e.2).property⟩,
    fun e => he (Subtype.ext e)⟩⟩

def sourceProjectedSingleMarks (n k i : ℕ) (hi : i < k)
    (U : ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (p : sourceTargetPrimeInterval n i) : Finset (Fin p.val) :=
  U (sourceLocalToGlobalPrime n k i hi p)

def sourceProjectedPairMarks (n k i : ℕ) (hi : i < k)
    (M : ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)) (e : sourceTargetPrimeInterval n i × sourceTargetPrimeInterval n i) :
    Finset (Fin e.1.val × Fin e.2.val) :=
  if h : e.1 ≠ e.2 then M (sourceLocalPairToGlobal n k i hi e h) else ∅

theorem source_projected_single_budget (n k i : ℕ) (hi : i < k)
    (U : ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)) :
    (∑ p : sourceTargetPrimeInterval n i, ((sourceProjectedSingleMarks n k i hi U p).card:ℝ)/p.val) ≤
      ∑ p : sourceTargetPrimeUnion n k,((U p).card:ℝ)/p.val := by
  let f := sourceLocalToGlobalPrime n k i hi
  let w (p : sourceTargetPrimeUnion n k) := ((U p).card:ℝ)/p.val
  have hInj : Function.Injective f := fun a b h => Subtype.ext
    (congrArg (fun p : sourceTargetPrimeUnion n k => p.val) h)
  have hS : (Finset.univ : Finset (sourceTargetPrimeInterval n i)).image f ⊆ Finset.univ :=
    Finset.subset_univ _
  calc
    _ = ∑ p ∈ (Finset.univ : Finset (sourceTargetPrimeInterval n i)).image f,w p :=
      (Finset.sum_image (fun a _ b _ h => hInj h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by dsimp [w]; positivity)

theorem source_projected_internal_pair_budget (n k i : ℕ) (hi : i < k)
    (M : ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)) :
    (∑ e ∈ sourceLocalOrderedPrimePairs (sourceTargetPrimeInterval n i),
      ((sourceProjectedPairMarks n k i hi M e).card:ℝ)/((e.1.val:ℝ)*e.2.val)) ≤
      ∑ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),((M e).card:ℝ)/((e.val.1:ℝ)*e.val.2) := by
  let S := sourceLocalOrderedPrimePairs (sourceTargetPrimeInterval n i)
  let f (e : S) := sourceLocalPairToGlobal n k i hi e.val
    (sourceLocalOrderedPrimePairs_distinct _ e.val e.property)
  let w (e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k)) :=
    ((M e).card:ℝ)/((e.val.1:ℝ)*e.val.2)
  have hInj : Function.Injective f := by
    intro a b h
    have h := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  calc
    _ = ∑ e : S,w (f e) := by
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro e he
      simp only [sourceProjectedPairMarks, dif_pos (sourceLocalOrderedPrimePairs_distinct _ _ e.property),w,f,
        sourceLocalPairToGlobal]
    _ = ∑ e ∈ (Finset.univ : Finset S).image f,w e :=
      (Finset.sum_image (fun a _ b _ h => hInj h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by dsimp [w]; positivity)

#print axioms source_projected_single_budget
#print axioms source_projected_internal_pair_budget
end
end QuantitativePratt
