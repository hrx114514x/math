import Suite.PPTV23ReversibleUniformization

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "B" => diagonalMatrixBlock (fun _ : I => A)
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 600000

def uniformizedBlocks (q : I→I→ℝ) (G : I→I→Local) (c : ℝ) (i j : I) : Local :=
  ((q i j/c:ℝ):ℂ)•G i j +
    if i=j then ((1-sourceExitRate q i/c:ℝ):ℂ)•LinearMap.id else 0

theorem uniformized_generator_diagonal (q : I→I→ℝ) (G : I→I→Local)
    (d c : ℝ) (X : M) (j : I) :
    B (uniformizedMap (reversibleJumpGenerator q G d) c X) j =
      ∑ i,uniformizedBlocks q G c i j (B X i) := by
  have e : B (uniformizedMap (reversibleJumpGenerator q G d) c X) j =
      B X j + ((c⁻¹:ℝ):ℂ)•B (reversibleJumpGenerator q G d X) j := rfl
  rw [e,reversible_generator_diagonal]
  simp only [uniformizedBlocks,LinearMap.add_apply,Finset.sum_add_distrib,
    LinearMap.smul_apply,smul_sub,Finset.smul_sum]
  have f (i : I) : (if i=j then ((1-sourceExitRate q i/c:ℝ):ℂ)•(LinearMap.id:Local) else 0) (B X i) =
      if i=j then ((1-sourceExitRate q i/c:ℝ):ℂ)•B X j else 0 := by
    split_ifs with h
    · subst i
      rfl
    · exact rfl
  simp_rw [f,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h (i : I) : (((c⁻¹:ℝ):ℂ)•((q i j:ℂ)•G i j (B X i))) =
      ((q i j/c:ℝ):ℂ)•G i j (B X i) := by
    rw [smul_smul,← Complex.ofReal_mul]
    congr 2
    simp [div_eq_mul_inv,mul_comm]
  simp_rw [h,smul_smul]
  have e2 : ((↑(c⁻¹:ℝ):ℂ)*↑(sourceExitRate q j)) = ((sourceExitRate q j/c:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp [div_eq_mul_inv,mul_comm]
  rw [e2]
  push_cast
  module

theorem uniformized_power_diagonal_succ (q : I→I→ℝ) (G : I→I→Local)
    (d c : ℝ) (X : M) (n : ℕ) (j : I) :
    let F := uniformizedMap (reversibleJumpGenerator q G d) c
    B (mapPower0 F (n+1) X) j =
      ∑ i,uniformizedBlocks q G c i j (B (mapPower0 F n X) i) := by
  dsimp only
  rw [mapPower0,LinearMap.comp_apply,uniformized_generator_diagonal]

theorem uniformized_block_cp (q : I→I→ℝ) (G : I→I→Local) (c : ℝ)
    (hc : 0<c) (bound : ∀ i,sourceExitRate q i≤c)
    (q0 : ∀ i j,0≤q i j) (Gcp : ∀ i j,(J (G i j)).PosSemidef)
    (i j : I) : (J (uniformizedBlocks q G c i j)).PosSemidef := by
  unfold uniformizedBlocks
  rw [choi_add_linear,choi_smul_linear]
  apply (LeanSuite.GlueV10.real_smul_psd _ (div_nonneg (q0 i j) hc.le) (Gcp i j)).add
  by_cases e : i=j
  · simp only [e,if_true,choi_smul_linear]
    apply LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr ((div_le_one hc).mpr (bound j)))
    exact (mapPower0_choi_psd (G j j) (Gcp j j) 0)
  · simp [e,choi_linear_zero,Matrix.PosSemidef.zero]

#print axioms uniformized_power_diagonal_succ
#print axioms uniformized_block_cp
end
end LeanSuite.PPTSlot
