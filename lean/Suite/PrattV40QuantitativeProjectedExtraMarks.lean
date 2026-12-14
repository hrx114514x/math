import Suite.PrattV40QuantitativeProjectedPivotMarks
import Suite.PrattV40QuantitativeActualExtraGroupEnergy
import Suite.PrattV40QuantitativeActualCompleteAssignmentBudget

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceProjectedExtraMarks (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (M : ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2))
    (x : SourceEarlierAssignments (sourceTargetPrimeInterval n) i)
    (q : sourceTargetPrimeInterval n i) : Finset (Fin q.val) :=
  @Finset.biUnion (Fin i) (Fin q.val) (Classical.decEq _) Finset.univ (fun a : Fin i =>
    sourceExtraMarkAt (fun j : Fin i => sourceTargetPrimeInterval n j.val)
      (fun j p => Fin p.val) (fun q : sourceTargetPrimeInterval n i => Fin q.val)
      (fun a p q => M (sourceEarlierToGlobalOrdered n k i hn hi a p q)) x
      (fun a => Real.exp ((93/100)*Real.log (((1000:ℕ)^a.val*n:ℕ):ℝ))) a q)

theorem source_projected_extra_mark_energy (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (M : ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2))
    (x : SourceEarlierAssignments (sourceTargetPrimeInterval n) i) (E : ℝ)
    (hE : (∑ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      ((M e).card:ℝ)/((e.val.1:ℝ)*e.val.2)) ≤ E) :
    (∑ q : sourceTargetPrimeInterval n i,
      ((sourceProjectedExtraMarks n k i hn hi M x q).card:ℝ)/q.val) ≤
      2*Real.exp ((7/100)*Real.log (((1000:ℕ)^(k-1)*n:ℕ):ℝ))*E := by
  let D := orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k)
  let w (e : D) := ((M e).card:ℝ)/((e.val.1:ℝ)*e.val.2)
  have hA := sourceActualEarlierPair_global_table n k i hn hi w (fun _ => by dsimp [w]; positivity)
  have hB := hA.trans hE
  have hScale (a : Fin i) : 0 < (((1000:ℕ)^a.val*n:ℕ):ℝ) ∧
      (((1000:ℕ)^a.val*n:ℕ):ℝ) ≤ (((1000:ℕ)^(k-1)*n:ℕ):ℝ) := by
    refine ⟨by exact_mod_cast (Nat.mul_pos (pow_pos (by decide) _) hn),?_⟩
    apply Nat.cast_le.mpr
    apply Nat.mul_le_mul_right
    have h : a.val ≤ k-1 := by have := a.isLt; omega
    exact pow_le_pow_right₀ (by decide) h
  have hP (a : Fin i) (p : sourceTargetPrimeInterval n a.val) :
      (0:ℝ) < p.val ∧ (p.val:ℝ) ≤ 2*(((1000:ℕ)^a.val*n:ℕ):ℝ) := by
    have H := mem_sourceTargetPrimeInterval.mp p.property
    exact ⟨by exact_mod_cast H.1.pos,by exact_mod_cast H.2.2⟩
  have H := source_actual_extra_group_energy
    (Finset.univ : Finset (Fin i)) (Finset.univ : Finset (sourceTargetPrimeInterval n i))
    (fun a => sourceTargetPrimeInterval n a.val) (fun a p => Fin p.val)
    (fun q : sourceTargetPrimeInterval n i => Fin q.val)
    (fun a p q => M (sourceEarlierToGlobalOrdered n k i hn hi a p q)) x
    (fun a => (((1000:ℕ)^a.val*n:ℕ):ℝ)) (fun a p => (p.val:ℝ)) _ E
    (fun q _ => by simpa only [Fintype.card_fin] using
      (mem_sourceTargetPrimeInterval.mp q.property).1.pos)
    (fun a _ => hScale a) (fun a _ p => hP a p) (by simpa only [Fintype.card_fin] using hB)
  simpa only [Fintype.card_fin,sourceProjectedExtraMarks] using H

#print axioms source_projected_extra_mark_energy
end
end QuantitativePratt
