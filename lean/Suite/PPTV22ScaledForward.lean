import Suite.PPTV15SeparableConeAlgebra
import Suite.PPTV22PreserveForward
import Suite.PPTV22LinkNormalize

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "Maps" => DependentBlockMaps H

theorem positively_scaled_forward_power (G : Maps)
    (hz : ∀ i j : Fin (m+2), i.val+1<j.val → G i j=0)
    (c : Fin (m+2)→Fin (m+2)→ℝ) (hc : ∀ i j, 0<c i j) (n : ℕ) :
    ∀ i j : Fin (m+2), j.val=i.val+(n+1) →
    ∃ d : ℝ, 0<d ∧ dependentBlockPow H (fun i j => (c i j:ℂ)•G i j) n i j
      =(d:ℂ)•dependentBlockPow H G n i j := by
  have hZ (i j : Fin (m+2)) (he : i.val+1<j.val) :
      (c i j:ℂ)•G i j=0 := by simp [hz i j he]
  induction n with
  | zero => exact fun i j _ => ⟨c i j,hc i j,rfl⟩
  | succ n ih =>
    intro i j h
    let l : Fin (m+2) := ⟨i.val+(n+1),by have hj := j.isLt; omega⟩
    have hl : l.val=i.val+(n+1) := rfl
    have hj : j.val=l.val+1 := by omega
    obtain ⟨d,hd,eq⟩ := ih i l hl
    refine ⟨c l j*d, mul_pos (hc l j) hd, ?_⟩
    rw [dependentBlockPow_unique_forward H _ hZ n i l j hl hj,
      dependentBlockPow_unique_forward H G hz n i l j hl hj,eq,
      LinearMap.smul_comp,LinearMap.comp_smul,smul_smul,Complex.ofReal_mul]

theorem mapFromChoi_smul_actual {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) (c : ℂ) :
    mapFromChoi (c•X)=c•mapFromChoi X := by
  apply choi_injective_actual
  rw [choi_mapFromChoi,choi_smul_linear,choi_mapFromChoi]

theorem productSeparable_positive_scale_iff {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) (c : ℝ) (hc : 0<c) :
    productSeparable ((c:ℂ)•X)↔productSeparable X := by
  constructor
  · intro h
    have hx := productSeparable_nonneg_smul _ h c⁻¹ (inv_nonneg.mpr hc.le)
    rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one,one_smul] at hx
    exact hx
  · intro h
    exact productSeparable_nonneg_smul _ h c hc.le

#print axioms positively_scaled_forward_power
#print axioms productSeparable_positive_scale_iff
end
end LeanSuite.PPTSlot
