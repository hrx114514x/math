import Suite.PrattV40QuantitativeEarlierPairSubledger
import Suite.PrattV40QuantitativeSourceTargetPrimeInterval
import Suite.PrattV40QuantitativePrimeFrequencyGrid

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceTargetPrimeUnion (n k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion (sourceTargetPrimeInterval n)

def sourceEarlierToGlobalOrdered (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (a : Fin i) (p : sourceTargetPrimeInterval n a.val)
    (q : sourceTargetPrimeInterval n i) :
    orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k) :=
  ⟨(p.val,q.val),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
    Finset.mem_biUnion.mpr ⟨a.val,Finset.mem_range.mpr (a.isLt.trans hi),p.property⟩,
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,q.property⟩⟩,
    (source_target_intervals_ordered hn a.isLt p.property q.property).ne⟩⟩

theorem sourceActualEarlierPair_global_table (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (w : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k) → ℝ)
    (hw : ∀ e,0 ≤ w e) :
    (∑ q : sourceTargetPrimeInterval n i,∑ a : Fin i,∑ p : sourceTargetPrimeInterval n a.val,
      w (sourceEarlierToGlobalOrdered n k i hn hi a p q)) ≤
      ∑ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),w e := by
  apply source_earlier_pair_subledger (Finset.univ : Finset (Fin i))
    (Finset.univ : Finset (sourceTargetPrimeInterval n i)) (fun a => sourceTargetPrimeInterval n a.val)
    Finset.univ (sourceEarlierToGlobalOrdered n k i hn hi) w
    (fun z _ => hw z) (fun _ _ _ _ _ => Finset.mem_univ _) 
  intro q hq q' hq' a ha a' ha' p p' he
  have hv := congrArg Subtype.val he
  have hp : p.val=p'.val := congrArg Prod.fst hv
  have hq : q=q' := Subtype.ext (congrArg Prod.snd hv)
  refine ⟨hq,?_⟩
  have haa : a=a' := by
    by_contra! h
    have he : a.val ≠ a'.val := fun e => h (Fin.ext e)
    have hD := source_target_intervals_disjoint hn he
    exact (Finset.disjoint_left.mp hD p.property (hp ▸ p'.property))
  subst a'
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hp))

#print axioms sourceActualEarlierPair_global_table
end
end QuantitativePratt
