import Suite.RankV10MatrixSplit
import Suite.GlueSeedSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped Matrix ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 1900000

private theorem local_psd_summand_mul_zero {n m : Type*} [Fintype n] [Fintype m]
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

private theorem local_psd_summand_left_zero {n m : Type*} [Fintype n] [Fintype m]
    {Y Z : Matrix n n ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (B : Matrix m n ℂ) (h : B*(Y+Z)=0) : B*Y=0 := by
  have hYh : Yᴴ = Y := hY.isHermitian
  have hZh : Zᴴ = Z := hZ.isHermitian
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_zero,
    hYh, hZh] at h'
  have hh := congrArg Matrix.conjTranspose (local_psd_summand_mul_zero hY hZ Bᴴ h')
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, hYh] using hh

/-- Every PSD summand is supported in the range of the sum; no full-rank
factor or chosen coordinate pivot is required. Separate a putative
output outside the range by an actual dual row. -/
theorem psd_summand_range_le_general
    {I : Type*} [Fintype I]
    {Y Z : Matrix I I ℂ} (hy : Y.PosSemidef) (hz : Z.PosSemidef) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.range (Y+Z).mulVecLin := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hnot
  let S := LinearMap.range (Y+Z).mulVecLin
  obtain ⟨l,hl,hS⟩ := Submodule.exists_dual_map_eq_bot_of_nmem (p := S) hnot inferInstance
  let D : Matrix Unit I ℂ := fun _ i => l (Pi.single i 1)
  have row (v : I → ℂ) : (D *ᵥ v) () = l v := by
    have hv : (∑ i : I, v i • Pi.single (f := fun _ : I => ℂ) i 1) = v := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,Finset.sum_ite_eq',eq_comm]
    rw [← hv, map_sum]
    change (∑ i, l (Pi.single i 1) * (∑ j : I, v j • Pi.single (f := fun _ : I => ℂ) j 1) i) = _
    rw [hv]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have h0 (v : I → ℂ) : l ((Y+Z) *ᵥ v) = 0 := by
    have hm : (Y+Z) *ᵥ v ∈ S := ⟨v,rfl⟩
    have he : l ((Y+Z) *ᵥ v) ∈ S.map l := ⟨_,hm,rfl⟩
    simpa only [hS,Submodule.mem_bot] using he
  have hDZ : D*(Y+Z)=0 := by
    apply Matrix.ext
    intro u j
    cases u
    have h := h0 (Pi.single j 1)
    rw [← row, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
    exact h
  have hDY := local_psd_summand_left_zero hy hz D hDZ
  obtain ⟨v,rfl⟩ := hx
  apply hl
  change l (Y*ᵥ v) = 0
  rw [← row (Y *ᵥ v), Matrix.mulVec_mulVec, hDY]
  simp

/-- A nonzero matched product projector as a PSD summand supplies an
actual nonzero product vector in the range of the full matrix. -/
theorem product_projector_summand_has_product_in_range
    {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) (R M : Matrix (A × B) (A × B) ℂ)
    (hR : R.PosSemidef) (hs : productRowGram a b + R = M)
    (hnz : ∃ i j, a i * b j ≠ 0) :
    let v : A × B → ℂ := fun i => star (a i.1) * star (b i.2)
    v ≠ 0 ∧ v ∈ LinearMap.range M.mulVecLin := by
  classical
  dsimp only
  let v : A × B → ℂ := fun i => star (a i.1) * star (b i.2)
  have hp : productRowGram a b = LeanSuite.GlueSeed.pureOuter v := by
    apply Matrix.ext
    intro i j
    change star (a i.1*b i.2) * (a j.1*b j.2) =
      (star (a i.1)*star (b i.2)) * star (star (a j.1)*star (b j.2))
    simp only [star_mul,star_star]
    ring
  obtain ⟨i,j,hn⟩ := hnz
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h (i,j)
    change star (a i)*star (b j)=0 at h0
    have h1 := congrArg star h0
    rw [star_mul,star_star,star_star,star_zero] at h1
    exact hn (by simpa [mul_comm] using h1)
  have hm : v ∈ LinearMap.range (productRowGram a b).mulVecLin := by
    rw [hp]
    exact LeanSuite.GlueSeed.pureVec_in_range v
  refine ⟨hv,?_⟩
  rw [← hs]
  exact psd_summand_range_le_general (productRowGram_psd a b) hR hm

#print axioms psd_summand_range_le_general
#print axioms product_projector_summand_has_product_in_range
end PPTRank
