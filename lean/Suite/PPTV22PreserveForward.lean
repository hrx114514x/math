import Suite.PPTV22Corner
import Suite.PPTV22FilledBlocks

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem directed_fill_zero_advancing (X : ForwardChoi H) (g : ℚ) (i j : Fin (m+2))
    (h : i.val<j.val) :
    directedCompletion H X g i j=mapFromChoi (X i j) := by
  have hne : i≠j := fun e => (lt_irrefl _) (e ▸ h)
  have hw : ¬(i=Fin.last (m+1) ∧ j=0) := by
    rintro ⟨rfl,rfl⟩
    exact Nat.not_lt_zero _ h
  simp [directedCompletion,fillTransitionMap,sourceDeficitMass,hne,hw]

theorem block_power_depends_only_forward (G F : DependentBlockMaps H)
    (hG : ∀ i j : Fin (m+2), i.val+1<j.val → G i j=0)
    (hF : ∀ i j : Fin (m+2), i.val+1<j.val → F i j=0)
    (same : ∀ i j : Fin (m+2), j.val=i.val+1 → G i j=F i j)
    (n : ℕ) : ∀ i j : Fin (m+2), j.val=i.val+(n+1) →
      dependentBlockPow H G n i j=dependentBlockPow H F n i j := by
  induction n with
  | zero => exact same
  | succ n ih =>
    intro i j h
    let l : Fin (m+2) := ⟨i.val+(n+1),by have hj := j.isLt; omega⟩
    have hl : l.val=i.val+(n+1) := rfl
    have hj : j.val=l.val+1 := by omega
    rw [dependentBlockPow_unique_forward H G hG n i l j hl hj,
      dependentBlockPow_unique_forward H F hF n i l j hl hj,same l j hj,ih i l hl]

theorem actual_completion_corner_unchanged (X : ForwardChoi H) (g : ℚ)
    (hs : ∀ i j : Fin (m+2), i.val+1<j.val → X i j=0) :
    dependentBlockPow H (directedCompletion H X g) m 0 (Fin.last (m+1)) =
      dependentBlockPow H (fun i j => mapFromChoi (X i j)) m 0 (Fin.last (m+1)) := by
  have h0 (i j : Fin (m+2)) (he : i.val+1<j.val) :
      mapFromChoi (X i j)=0 := by
    apply choi_injective_actual
    rw [choi_mapFromChoi,hs i j he]
    rfl
  refine block_power_depends_only_forward H _ _ (fun i j he => ?_) h0 (fun i j he => ?_) m
    0 (Fin.last (m+1)) (by simp)
  · rw [directed_fill_zero_advancing H X g i j (by omega),h0 i j he]
  · exact directed_fill_zero_advancing H X g i j (by omega)

#print axioms actual_completion_corner_unchanged
end
end LeanSuite.PPTSlot
