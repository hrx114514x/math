import Suite.PPTV23SourceReversibleExit
import Suite.PPTV23SourceReversibleChannelFacts

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {N : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "I" => Fin (N+1)
local notation "H" => (fun _ : I => A)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def lineWeight (q : ℝ) (i j : I) : ℝ :=
  (if sourcePathAdjacent i j then q else 0) +
    (if i=j then 1-(∑ k : I,if sourcePathAdjacent i k then q else 0) else 0)

def lineStep (F R : L) (i j : I) : L :=
  if i.val+1=j.val then F else if j.val+1=i.val then R else D

def lineBlocks (q : ℝ) (F R : L) (i j : I) : L :=
  (lineWeight q i j:ℂ)•lineStep F R i j

theorem lineWeight_symm (q : ℝ) (i j : I) : lineWeight q i j=lineWeight q j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [lineWeight,h,Ne.symm h,sourcePathAdjacent,or_comm]

theorem lineWeight_sum_one (q : ℝ) (i : I) : (∑ j,lineWeight q i j)=1 := by
  simp [lineWeight,Finset.sum_add_distrib]

theorem lineWeight_nonneg (q : ℝ) (h0 : 0≤q) (h1 : q≤1/2) (i j : I) :
    0≤lineWeight q i j := by
  unfold lineWeight
  apply add_nonneg
  · split <;> simp [h0]
  · split
    · apply sub_nonneg.mpr
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have d : (((Finset.univ.filter (sourcePathAdjacent i)).card:ℕ):ℝ)≤2 := by
        exact_mod_cast sourcePath_two_adjacent i
      have u := mul_le_mul_of_nonneg_right d h0
      linarith
    · rfl

theorem lineStep_facts (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace) (i j : I) :
    lineStep F R i j 1=1 ∧ ∀ X, (lineStep F R i j X).trace=X.trace := by
  unfold lineStep
  split_ifs
  · exact ⟨fu,ft⟩
  · exact ⟨ru,rt⟩
  · exact depolarize_bistock_actual

theorem lineBalanced (q : ℝ) (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace) :
    let G := assembledBlockLinearMap H (lineBlocks q F R)
    G 1=1 ∧ ∀ X,(G X).trace=X.trace := by
  dsimp only
  constructor
  · apply assembledBlockChannel_unital
    intro j
    simp only [lineBlocks,LinearMap.smul_apply,(lineStep_facts F R fu ru ft rt _ _).1,← Finset.sum_smul,
      ← Complex.ofReal_sum]
    simp_rw [lineWeight_symm q _ j,lineWeight_sum_one]
    simp
  · apply assembledBlockChannel_tp
    intro i X
    simp only [lineBlocks,LinearMap.smul_apply,Matrix.trace_smul,(lineStep_facts F R fu ru ft rt _ _).2,
      ← Finset.sum_smul,← Complex.ofReal_sum,lineWeight_sum_one,Complex.ofReal_one,one_smul]

theorem lineHS (q : ℝ) (F R : L) (rev : hsAdjointChoi (J F)=J R) :
    HSSelfAdjoint (assembledBlockLinearMap H (lineBlocks q F R)) := by
  apply choi_hsSymmetric_selfAdjoint
  apply assembled_hsSymmetric
  intro i j
  simp only [lineBlocks,choi_smul_linear,choiAdjoint_real_smul,lineWeight_symm q i j]
  have back : hsAdjointChoi (J R)=J F := by rw [←rev,hsAdjointChoi_involutive]
  by_cases h : i.val+1=j.val
  · have hn : j.val+1≠i.val := by omega
    simp [lineStep,h,hn,rev]
  · by_cases hn : j.val+1=i.val
    · simp [lineStep,h,hn,back]
    · simp [lineStep,h,hn,hs_depolarizing_choi]

theorem lineForward (q : ℝ) (F R : L) (i j : I) (h : i.val+1=j.val) :
    lineBlocks q F R i j=(q:ℂ)•F := by
  have ne : i≠j := by intro h; subst j; omega
  simp [lineBlocks,lineWeight,lineStep,sourcePathAdjacent,h,ne]

theorem lineNoShort (q : ℝ) (F R : L) (i j : I) (h : i.val+1<j.val) :
    lineBlocks q F R i j=0 := by
  have a : i.val+1≠j.val := by omega
  have b : j.val+1≠i.val := by omega
  have c : i≠j := by intro e; subst j; omega
  simp [lineBlocks,lineWeight,sourcePathAdjacent,a,b,c]

#print axioms lineBalanced
#print axioms lineHS
end
end LeanSuite.PPTSlot
