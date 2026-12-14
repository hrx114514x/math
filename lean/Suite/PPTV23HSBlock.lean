import Suite.PPTV23HSAdjoint

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)
local notation "J" => PPTChoi.choi

def HSSelfAdjoint {A : Type} [Fintype A] (G : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) : Prop :=
  ∀ X Y, hsPair (G X) Y=hsPair X (G Y)

theorem choi_hsSymmetric_selfAdjoint {A : Type} [Fintype A] [DecidableEq A]
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) (h : hsAdjointChoi (J G)=J G) :
    HSSelfAdjoint G := by
  have kk : mapFromChoi (J G)=G := by
    apply choi_injective_actual
    exact choi_mapFromChoi _
  intro X Y
  simpa only [h,kk] using mapFromChoi_hsAdjoint (J G) X Y

theorem assembled_hsSymmetric (F : DependentBlockMaps H)
    (sym : ∀ i j, hsAdjointChoi (J (F i j))=J (F j i)) :
    hsAdjointChoi (J (assembledBlockLinearMap H F))=J (assembledBlockLinearMap H F) := by
  ext p q
  by_cases h : p.1.1=q.1.1 ∧ p.2.1=q.2.1
  · rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
    rcases q with ⟨⟨i',a'⟩,⟨j',b'⟩⟩
    obtain ⟨rfl,rfl⟩ := h
    change star (J (assembledBlockLinearMap H F)
      (pairBlockEmbed H j i (b,a)) (pairBlockEmbed H j i (b',a'))) = J (assembledBlockLinearMap H F)
      (pairBlockEmbed H i j (a,b)) (pairBlockEmbed H i j (a',b'))
    rw [assembled_choi_inside,assembled_choi_inside]
    exact congrFun (congrFun (sym j i) (a,b)) (a',b')
  · change star (J (assembledBlockLinearMap H F) p.swap q.swap)=J (assembledBlockLinearMap H F) p q
    rw [assembled_choi_outside H F p q (not_and_or.mp h)]
    have hh := (not_and_or.mp h).symm
    rw [assembled_choi_outside H F p.swap q.swap hh,star_zero]

theorem hsSelfAdjoint_square_positive {A : Type} [Fintype A]
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) (h : HSSelfAdjoint G) (X : Matrix A A ℂ) :
    0≤(hsPair X ((G.comp G) X)).re := by
  rw [LinearMap.comp_apply,← h X (G X)]
  simp only [hsPair,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg (fun j _ => by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _)

#print axioms assembled_hsSymmetric
#print axioms hsSelfAdjoint_square_positive
end
end LeanSuite.PPTSlot
