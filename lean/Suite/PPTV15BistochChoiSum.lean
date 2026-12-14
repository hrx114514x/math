import Suite.PPTV15BistochChoi
import Suite.PPTV15GroupedPos
import Suite.PPTV15CompletionPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)
local notation "C" => Matrix (K×K) (K×K) ℂ

theorem in_range_pairBlock (i j : I) (p : K×K) :
    p∈Set.range (pairBlockEmbed H i j) ↔ p.1.1=i ∧ p.2.1=j := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨rfl,rfl⟩
  · rcases p with ⟨⟨ip,ap⟩,⟨jp,bp⟩⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨(ap,bp),rfl⟩

theorem diagonalBlock_unit_off (k i j : I) (a : H i) (b : H j)
    (h : k≠i ∨ k≠j) :
    diagonalMatrixBlock H (Matrix.stdBasisMatrix (⟨i,a⟩:K) ⟨j,b⟩ (1:ℂ)) k=0 := by
  ext x y
  simp only [diagonalMatrixBlock,Matrix.submatrix_apply,Matrix.stdBasisMatrix,Matrix.of_apply,Matrix.zero_apply]
  have hp : ¬((⟨i,a⟩:K)=⟨k,x⟩ ∧ (⟨j,b⟩:K)=⟨k,y⟩) := by
    rintro ⟨e,f⟩
    rcases h with h|h
    · exact h (congrArg Sigma.fst e).symm
    · exact h (congrArg Sigma.fst f).symm
  rw [if_neg hp]

theorem diagonalBlock_unit_on (i : I) (a b : H i) :
    diagonalMatrixBlock H (Matrix.stdBasisMatrix (⟨i,a⟩:K) ⟨i,b⟩ (1:ℂ)) i =
      Matrix.stdBasisMatrix a b 1 := by
  ext x y
  simp [diagonalMatrixBlock,Matrix.stdBasisMatrix,Sigma.mk.inj_iff]

theorem assembled_choi_inside
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (i j : I) (p q : H i×H j) :
    PPTChoi.choi (assembledBlockLinearMap H G) (pairBlockEmbed H i j p) (pairBlockEmbed H i j q) =
      PPTChoi.choi (G i j) p q := by
  simp only [PPTChoi.choi,Matrix.of_apply,pairBlockEmbed,assembledBlockLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
    assembledBlockChannel,dif_pos trivial]
  rw [Finset.sum_eq_single i]
  · rw [diagonalBlock_unit_on]
  · intro k _ hk
    rw [diagonalBlock_unit_off H k i i p.1 q.1 (Or.inl hk),map_zero]
  · simp

theorem assembled_choi_outside
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (p q : K×K) (hn : p.1.1≠q.1.1 ∨ p.2.1≠q.2.1) :
    PPTChoi.choi (assembledBlockLinearMap H G) p q=0 := by
  rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
  rcases q with ⟨⟨i',a'⟩,⟨j',b'⟩⟩
  by_cases h : j=j'
  · subst j'
    have hi : i≠i' := hn.resolve_right (by simp)
    simp only [PPTChoi.choi,Matrix.of_apply,assembledBlockLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
      assembledBlockChannel,dif_pos trivial]
    have e : (∑ k, G k j (diagonalMatrixBlock H
        (Matrix.stdBasisMatrix (⟨i,a⟩:K) ⟨i',a'⟩ (1:ℂ)) k))=0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k=i
      · subst k
        rw [diagonalBlock_unit_off H i i i' a a' (Or.inr hi),map_zero]
      · rw [diagonalBlock_unit_off H k i i' a a' (Or.inl hk),map_zero]
    rw [e]
    rfl
  · simp [PPTChoi.choi,assembledBlockLinearMap,assembledBlockChannel,h]

/-- The global Choi matrix of the actual block map is the orthogonal
sum of the embedded local Choi matrices. -/
theorem assembled_choi_eq_sum
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ) :
    PPTChoi.choi (assembledBlockLinearMap H G)=
      ∑ ij : I×I, pairBlockLift H ij.1 ij.2 (PPTChoi.choi (G ij.1 ij.2)) := by
  ext p q
  simp only [Matrix.sum_apply]
  by_cases h : p.1.1=q.1.1 ∧ p.2.1=q.2.1
  · rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
    rcases q with ⟨⟨i',a'⟩,⟨j',b'⟩⟩
    obtain ⟨rfl,rfl⟩ := h
    change PPTChoi.choi (assembledBlockLinearMap H G) (pairBlockEmbed H i j (a,b))
      (pairBlockEmbed H i j (a',b')) = _
    rw [assembled_choi_inside,Finset.sum_eq_single (i,j)]
    · exact (pairBlockLift_entry_on H i j _ _ _).symm
    · rintro ⟨k,l⟩ _ hx
      apply pairBlockLift_entry_off
      left
      intro e
      have ee := (in_range_pairBlock H k l _).mp e
      exact hx (Prod.ext ee.1.symm ee.2.symm)
    · simp
  · rw [assembled_choi_outside H G p q (not_and_or.mp h)]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ _
    apply pairBlockLift_entry_off
    by_cases hp : p∈Set.range (pairBlockEmbed H i j)
    · right
      intro hq
      have hp' := (in_range_pairBlock H i j p).mp hp
      have hq' := (in_range_pairBlock H i j q).mp hq
      exact h ⟨hp'.1.trans hq'.1.symm,hp'.2.trans hq'.2.symm⟩
    · exact Or.inl hp

theorem assembled_choi_psd
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (hG : ∀ i j, (PPTChoi.choi (G i j)).PosSemidef) :
    (PPTChoi.choi (assembledBlockLinearMap H G)).PosSemidef := by
  rw [assembled_choi_eq_sum]
  have h (s : Finset (I×I)) :
      (∑ ij∈s, pairBlockLift H ij.1 ij.2 (PPTChoi.choi (G ij.1 ij.2))).PosSemidef := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0:C).PosSemidef)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (pairBlockLift_psd H a.1 a.2 _ (hG a.1 a.2)).add ih
  exact h _

#print axioms assembled_choi_eq_sum
#print axioms assembled_choi_psd
end
end LeanSuite.PPTSlot
