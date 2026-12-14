import Suite.PrattResumeLabelDepthOrderedSamplingSubprob

namespace Pratt
open scoped Classical BigOperators
noncomputable section

def prattActualOrderedTupleRow (u : ℝ) (p k : ℕ) : Finset (PrattPrimeTuple (prattLabelExpPrimeCut u) k) :=
  (prattPrimeTupleDistinct (prattLabelExpPrimeCut u) k).filter
    (fun f=>∀ i,(f i).val∈children p)

/-- Add exactly the missing row mass at the cemetery point. The
weights on valid ordered tuples are literally unchanged. -/
def prattActualOrderedTupleCemeteryWeight (u : ℝ) (p k : ℕ) :
    Option (PrattPrimeTuple (prattLabelExpPrimeCut u) k)→ℝ
  | none => 1-∑ f∈prattActualOrderedTupleRow u p k,prattLabelTupleSamplingWeight u f
  | some f => if f∈prattActualOrderedTupleRow u p k then prattLabelTupleSamplingWeight u f else 0

theorem pratt_label_actual_ordered_cemetery_probability
    (u : ℝ) (hu : 0<u) (p : ℕ) (hp : p∈prattLabelExpPrimeCut u) (k : ℕ) :
    (∀ f,0≤prattActualOrderedTupleCemeteryWeight u p k f) ∧
      (∑ f,prattActualOrderedTupleCemeteryWeight u p k f)=1 := by
  obtain ⟨hN,hS⟩ := pratt_label_depth_actual_ordered_sampling_subprob u hu p hp k
  change (∀ f∈prattActualOrderedTupleRow u p k,0≤prattLabelTupleSamplingWeight u f) at hN
  change (∑ f∈prattActualOrderedTupleRow u p k,prattLabelTupleSamplingWeight u f)≤1 at hS
  constructor
  · intro f
    cases f with
    | none => exact sub_nonneg.mpr hS
    | some g =>
      rw [prattActualOrderedTupleCemeteryWeight]
      split
      · exact hN g (by assumption)
      · exact le_rfl
  · rw [Fintype.sum_option]
    simp only [prattActualOrderedTupleCemeteryWeight]
    rw [←Finset.sum_filter]
    have h : (Finset.univ.filter (fun f=>f∈prattActualOrderedTupleRow u p k))=
        prattActualOrderedTupleRow u p k := by ext f; simp
    rw [h]
    ring

#print axioms pratt_label_actual_ordered_cemetery_probability
end
end Pratt
