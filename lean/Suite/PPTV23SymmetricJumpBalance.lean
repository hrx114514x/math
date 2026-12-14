import Suite.PPTV23SymmetricJumpGenerator

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "J" => PPTChoi.choi

theorem sourceBlockDephase_unital : (sourceBlockDephase : E) 1=1 := by
  change assembledBlockChannel (fun _ : I => A) (fun i j => if i=j then LinearMap.id else 0) 1=1
  apply assembledBlockChannel_unital
  intro j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem source_jumps_and_loss_on_one (q : I→I→ℝ) (G : I→I→Local)
    (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1) :
    sourceWeightedJumps q G 1=sourceLoss q 1 := by
  have hb (i : I) : diagonalMatrixBlock (fun _ : I => A) (1:M) i=1 := by
    ext p r
    simp [diagonalMatrixBlock,Matrix.one_apply,Sigma.mk.inj_iff]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i=j
  · subst j
    simp only [sourceWeightedJumps,assembledBlockLinearMap,LinearMap.coe_mk,AddHom.coe_mk,assembledBlockChannel,
      Matrix.of_apply,dif_pos trivial,LinearMap.smul_apply,hb,gu,sourceLoss,sourceExitRate]
    simp_rw [qs _ i]
    rw [show ((∑ j,q i j)+(∑ j,q i j))/2=∑ j,q i j by ring,Complex.ofReal_sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Finset.sum_mul,
      Sigma.mk.inj_iff,heq_eq_eq,true_and]
  · simp [e,sourceWeightedJumps,assembledBlockLinearMap,assembledBlockChannel,sourceLoss,Matrix.one_apply,Sigma.mk.inj_iff]

theorem hsPair_one_trace (X : M) : hsPair 1 X=X.trace := by
  simp only [hsPair,Matrix.trace,Matrix.diag_apply,Matrix.one_apply,apply_ite (star : ℂ→ℂ),
    star_zero,star_one,ite_mul,one_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem actual_reversible_generator_balance (q : I→I→ℝ) (G : I→I→Local) (dephase : ℝ)
    (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) :
    let L := reversibleJumpGenerator q G dephase
    L 1=0 ∧ ∀ X,(L X).trace=0 := by
  let L := reversibleJumpGenerator q G dephase
  have one : L 1=0 := by
    simp [L,reversibleJumpGenerator,sourceBlockDephase_unital,source_jumps_and_loss_on_one q G qs gu]
  refine ⟨one,fun X => ?_⟩
  rw [← hsPair_one_trace,← source_reversible_generator_HS q G dephase qs gs 1 X,one]
  simp [hsPair]

#print axioms actual_reversible_generator_balance
end
end LeanSuite.PPTSlot
