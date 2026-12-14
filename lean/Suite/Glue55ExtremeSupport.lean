import Suite.Glue55

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

/-- A zero direction of a sum of PSD matrices is a zero direction
of each summand. The matrix form allows arbitrarily many columns. -/
theorem psd_summand_mul_zero {n m : Type} [Fintype n] [Fintype m]
    {Y Z : Matrix n n ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (B : Matrix n m ℂ) (h : (Y+Z)*B=0) : Y*B=0 := by
  classical
  ext i j
  let v : n → ℂ := fun k => B k j
  have hv : (Y+Z) *ᵥ v = 0 := by
    funext k
    exact congrFun (congrFun h k) j
  have hadd : star v ⬝ᵥ (Y *ᵥ v) + star v ⬝ᵥ (Z *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv, dotProduct_zero]
  have hp : star v ⬝ᵥ (Y *ᵥ v) = 0 := by
    have hy := hY.2 v
    have hz := hZ.2 v
    apply le_antisymm _ hy
    rw [← hadd]
    exact le_add_of_nonneg_right hz
  exact congrFun ((hY.dotProduct_mulVec_zero_iff v).mp hp) i

theorem psd_summand_left_zero {n m : Type} [Fintype n] [Fintype m]
    {Y Z : Matrix n n ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (B : Matrix m n ℂ) (h : B*(Y+Z)=0) : B*Y=0 := by
  have hYh : Yᴴ = Y := hY.isHermitian
  have hZh : Zᴴ = Z := hZ.isHermitian
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_zero,
    hYh, hZh] at h'
  have hh := congrArg Matrix.conjTranspose (psd_summand_mul_zero hY hZ Bᴴ h')
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, hYh] using hh

/-- If a sum of PSD matrices is supported by the column space of U, every
summand has a compression in those coordinates. An orthogonal projector
is not required: P = U W just has to fix the sum. -/
theorem psd_summand_compression {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    {Y Z : Matrix n n ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (U : Matrix n m ℂ) (W : Matrix m n ℂ)
    (h : (U*W)*(Y+Z)=Y+Z) :
    U * (W * Y * Wᴴ) * Uᴴ = Y := by
  have hzero : (1-U*W)*(Y+Z)=0 := by rw [sub_mul, one_mul, h, sub_self]
  have hlzero := psd_summand_left_zero hY hZ _ hzero
  have hp : (U*W)*Y=Y := by
    rw [sub_mul, one_mul, sub_eq_zero] at hlzero
    exact hlzero.symm
  have hp' : Y*(U*W)ᴴ=Y := by
    have hYh : Yᴴ = Y := hY.isHermitian
    simpa only [Matrix.conjTranspose_mul, hYh]
      using congrArg Matrix.conjTranspose hp
  calc
    _ = ((U*W)*Y)*(U*W)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Y := by rw [hp, hp']

theorem ptLinear_add (Y Z : Matrix (Fin 25) (Fin 25) ℂ) :
    ptLeft (Y+Z) = ptLeft Y+ptLeft Z := by ext i j; rfl

theorem ptLinear_smul (c : ℂ) (Y : Matrix (Fin 25) (Fin 25) ℂ) :
    ptLeft (c • Y) = c • ptLeft Y := by ext i j; rfl

#print axioms psd_summand_compression
end LeanSuite.Glue55
