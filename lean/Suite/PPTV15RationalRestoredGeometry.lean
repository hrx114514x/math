import Suite.PPTV15TensorSpanProjector
import Suite.PPTV15Restore

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

theorem rationalColumnSpan_span_coeffRat (v : I→A→ℂ) (hv : ∀ i a, CoeffRat (v i a)) :
    RationalColumnSpan (Submodule.span ℂ (Set.range v)) := by
  classical
  choose z hz using hv
  let E : Matrix A I ℚ := fun a i => z i a
  obtain ⟨k,D,_,hD⟩ := rational_span_select_basis E
  refine ⟨k,D,fun w => ?_⟩
  rw [← hD w,Submodule.mem_span_range_iff_exists_fun]
  have e (c : I→ℂ) : (∑ i,c i•v i)=cplxRatBasis E*ᵥc := by
    ext i
    simp [Matrix.mulVec,dotProduct,cplxRatBasis,E,hz,mul_comm]
  simp_rw [e]

theorem rationalColumnSpan_line (v : A→ℂ) (hv : ∀ a, CoeffRat (v a)) :
    RationalColumnSpan (Submodule.span ℂ ({v}:Set (A→ℂ))) := by
  have h := rationalColumnSpan_span_coeffRat (fun _ : Unit => v) (fun _ a => hv a)
  simpa using h

theorem rationalColumnSpan_diffSpace (a : A→ℂ) (c : I→A→ℂ)
    (ha : ∀ j, CoeffRat (a j)) (hc : ∀ i j, CoeffRat (c i j)) :
    RationalColumnSpan (diffSpace a c) :=
  rationalColumnSpan_span_coeffRat (fun i => a-c i) (fun i a => coeffRat_sub (ha a) (hc i a))

def restoredLocalSpace {k : ℕ} (D : Submodule ℂ (A→ℂ)) (a : A→ℂ)
    (j : Fin k) (U : Submodule ℂ (A→ℂ)) (i : Fin k) : Submodule ℂ (A→ℂ) :=
  if i=j then U else if i.val<j.val then D else Submodule.span ℂ ({a}:Set (A→ℂ))

theorem rational_restored_wordSpan {k : ℕ} (D : Submodule ℂ (A→ℂ)) (a : A→ℂ)
    (j : Fin k) (U : Submodule ℂ (A→ℂ))
    (hD : RationalColumnSpan D) (hU : RationalColumnSpan U) (ha : ∀ i, CoeffRat (a i)) :
    RationalColumnSpan (productWordSpan (restoredLocalSpace D a j U)) := by
  apply rational_productWordSpan
  intro i
  unfold restoredLocalSpace
  split_ifs
  · exact hU
  · exact hD
  · exact rationalColumnSpan_line _ ha

theorem terminalFirst_productWordSpan (k : ℕ) (D : Submodule ℂ (A→ℂ)) :
    terminalFirst k D=productWordSpan (fun _ : Fin k => D) := by
  unfold terminalFirst productWordSpan
  congr 1
  ext v
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨fun i => (d i).val,fun i => (d i).property,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨fun i => ⟨d i,hd i⟩,rfl⟩

/-- The source's prefix subspace lies in the stated rational product
geometry and therefore its exact cover goes through this geometry. -/
theorem liftedFirst_le_restored_wordSpan {k : ℕ} (D : Submodule ℂ (A→ℂ)) (a : A→ℂ)
    (j : Fin k) (U : Submodule ℂ (A→ℂ)) :
    liftedFirst D a j U≤productWordSpan (restoredLocalSpace D a j U) := by
  classical
  apply iSup_le
  intro d
  rintro w ⟨u,hu,rfl⟩
  apply Submodule.subset_span
  let v (i : Fin k) := if i=j then u else if i.val<j.val then (d i).val else a
  refine ⟨v,fun i => ?_,?_⟩
  · unfold restoredLocalSpace v
    split_ifs
    · exact hu
    · exact (d i).property
    · exact Submodule.subset_span (Set.mem_singleton _)
  · ext x
    change ((∏ i ∈ Finset.univ.erase j, if i.val<j.val then (d i).val (x i) else a (x i))*u (x j))
      = ∏ i,v i (x i)
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i.val<j.val <;> simp only [v,if_neg (Finset.ne_of_mem_erase hi),h,if_true,if_false]
    · simp [v]

#print axioms rationalColumnSpan_diffSpace
#print axioms rational_restored_wordSpan
#print axioms liftedFirst_le_restored_wordSpan
end
end LeanSuite.PPTSlot
