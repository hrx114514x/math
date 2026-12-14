import Suite.RankMatrixGram
import Suite.RankV10SplitRow

open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2000000

/-- The Gram matrix of the scalar product row with coordinates a_i b_j. -/
def productRowGram {A B : Type*} (a : A → ℂ) (b : B → ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun i j => star (a i.1 * b i.2) * (a j.1 * b j.2)

theorem productRowGram_psd {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) : (productRowGram a b).PosSemidef := by
  let L : Matrix Unit (A × B) ℂ := Matrix.of fun _ j => a j.1 * b j.2
  have hL : Lᴴ * L = productRowGram a b := by
    apply Matrix.ext
    intro i j
    simp [L, productRowGram, Matrix.mul_apply]
  rw [← hL]
  exact Matrix.posSemidef_conjTranspose_mul_self L

theorem partialFirst_productRowGram {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) :
    partialFirst (productRowGram a b) = productRowGram (fun i => star (a i)) b := by
  apply Matrix.ext
  intro i j
  change star (a j.1 * b i.2) * (a i.1 * b j.2) =
    star (star (a i.1) * b i.2) * (star (a j.1) * b j.2)
  rw [star_mul,star_mul,star_star]
  ring

private theorem inner_after_removing_unit_row {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u x y : E) (hu : ⟪u,u⟫_ℂ = 1) (p q : ℂ)
    (hx : ⟪u,x⟫_ℂ = p) (hy : ⟪u,y⟫_ℂ = q) :
    ⟪x-p • u,y-q • u⟫_ℂ = ⟪x,y⟫_ℂ - star p * q := by
  have hxu : ⟪x,u⟫_ℂ = star p := by rw [←inner_conj_symm,hx]; rfl
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    hu,hx,hy,hxu,mul_one,starRingEnd_apply]
  ring

/-- The original finite PPT matrix splits as the actual product projector
and a PPT remainder when matched unit product rows exist in its two
literal Gram factorizations. This identifies the residual in the PPT
cone, not merely as a family obeying a cross identity. -/
theorem matched_unit_rows_give_PPT_decomposition
    {A B : Type*} [Fintype A] [Fintype B]
    (M C Cp : Matrix (A × B) (A × B) ℂ)
    (hM : M = Cᴴ*C) (hMp : partialFirst M = Cpᴴ*Cp)
    (u up : EuclideanSpace ℂ (A × B))
    (hu : ⟪u,u⟫_ℂ = 1) (hup : ⟪up,up⟫_ℂ = 1)
    (a : A → ℂ) (b : B → ℂ)
    (row : ∀ i j, ⟪u,euclideanColumn C (i,j)⟫_ℂ = a i * b j)
    (rowp : ∀ i j, ⟪up,euclideanColumn Cp (i,j)⟫_ℂ = star (a i) * b j) :
    ∃ R : Matrix (A × B) (A × B) ℂ,
      productRowGram a b + R = M ∧
      (productRowGram a b).PosSemidef ∧
      (partialFirst (productRowGram a b)).PosSemidef ∧
      R.PosSemidef ∧ (partialFirst R).PosSemidef := by
  classical
  let C0 (i j) := euclideanColumn C (i,j)
  let Cp0 (i j) := euclideanColumn Cp (i,j)
  have gram : CrossGram C0 Cp0 := by
    intro x z y w
    rw [show Cp0 x y = euclideanColumn Cp (x,y) by rfl, show Cp0 z w = euclideanColumn Cp (z,w) by rfl,
      show C0 z y = euclideanColumn C (z,y) by rfl, show C0 x w = euclideanColumn C (x,w) by rfl,
      inner_euclideanColumn,inner_euclideanColumn, ← hM, ← hMp]
    rfl
  let Cr (i j) := C0 i j - (a i * b j) • u
  let Cpr (i j) := Cp0 i j - (star (a i) * b j) • up
  have restCross : CrossGram Cr Cpr := matched_product_row_split gram u up hu hup a b row rowp
  let D : Matrix (A × B) (A × B) ℂ := Matrix.of
    fun i j => (EuclideanSpace.equiv (A × B) ℂ) (Cr j.1 j.2) i
  let Dp : Matrix (A × B) (A × B) ℂ := Matrix.of
    fun i j => (EuclideanSpace.equiv (A × B) ℂ) (Cpr j.1 j.2) i
  have cd (i : A × B) : euclideanColumn D i = Cr i.1 i.2 := by
    change (EuclideanSpace.equiv (A × B) ℂ).symm ((EuclideanSpace.equiv (A × B) ℂ) _) = _
    exact (EuclideanSpace.equiv (A × B) ℂ).symm_apply_apply _
  have cdp (i : A × B) : euclideanColumn Dp i = Cpr i.1 i.2 := by
    change (EuclideanSpace.equiv (A × B) ℂ).symm ((EuclideanSpace.equiv (A × B) ℂ) _) = _
    exact (EuclideanSpace.equiv (A × B) ℂ).symm_apply_apply _
  let R := Dᴴ*D
  have hp : partialFirst R = Dpᴴ*Dp := by
    apply Matrix.ext
    intro i j
    change (Dᴴ*D) (j.1,i.2) (i.1,j.2) = (Dpᴴ*Dp) i j
    rw [← inner_euclideanColumn, ← inner_euclideanColumn, cd, cd, cdp, cdp]
    exact (restCross i.1 j.1 i.2 j.2).symm
  refine ⟨R,?_,productRowGram_psd a b,?_,Matrix.posSemidef_conjTranspose_mul_self D,?_⟩
  · apply Matrix.ext
    intro i j
    change star (a i.1 * b i.2) * (a j.1 * b j.2) + (Dᴴ*D) i j = M i j
    rw [← inner_euclideanColumn, cd, cd,hM,← inner_euclideanColumn]
    change star (a i.1 * b i.2) * (a j.1 * b j.2) +
      ⟪euclideanColumn C i - (a i.1 * b i.2) • u,
        euclideanColumn C j - (a j.1 * b j.2) • u⟫_ℂ = _
    rw [inner_after_removing_unit_row u _ _ hu _ _ (row i.1 i.2) (row j.1 j.2)]
    ring
  · rw [partialFirst_productRowGram]
    exact productRowGram_psd _ _
  · rw [hp]
    exact Matrix.posSemidef_conjTranspose_mul_self Dp

/-- A nonproduct PPT extreme ray cannot have any pair of nonzero
matched product rows in its unit Gram coordinates. The extremality
premise is the actual cone decomposition condition, not an abstract
axiom forbidding those rows. -/
theorem extreme_nonproduct_has_no_matched_unit_rows
    {A B : Type*} [Fintype A] [Fintype B]
    (M C Cp : Matrix (A × B) (A × B) ℂ)
    (hM : M = Cᴴ*C) (hMp : partialFirst M = Cpᴴ*Cp)
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (nonproduct : ∀ (a : A → ℂ) (b : B → ℂ) (c : ℂ), M ≠ c • productRowGram a b)
    (u up : EuclideanSpace ℂ (A × B))
    (hu : ⟪u,u⟫_ℂ=1) (hup : ⟪up,up⟫_ℂ=1)
    (a : A → ℂ) (b : B → ℂ)
    (nonzero : ∃ i j, a i * b j ≠ 0)
    (row : ∀ i j, ⟪u, euclideanColumn C (i,j)⟫_ℂ = a i * b j)
    (rowp : ∀ i j, ⟪up, euclideanColumn Cp (i,j)⟫_ℂ = star (a i) * b j) : False := by
  obtain ⟨R,hs,hY,hYp,hR,hRp⟩ :=
    matched_unit_rows_give_PPT_decomposition M C Cp hM hMp u up hu hup a b row rowp
  obtain ⟨r,_,hr⟩ := extreme (productRowGram a b) R hs hY hYp hR hRp
  obtain ⟨i,j,hij⟩ := nonzero
  have hne : productRowGram a b ≠ 0 := by
    intro h
    have h0 := congrArg (fun N : Matrix (A × B) (A × B) ℂ => N (i,j) (i,j)) h
    exact mul_ne_zero (by simpa using hij) hij h0
  have hr0 : (r:ℂ) ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using hr)
  apply nonproduct a b ((r:ℂ)⁻¹)
  rw [hr,smul_smul,inv_mul_cancel₀ hr0,one_smul]

#print axioms productRowGram_psd
#print axioms partialFirst_productRowGram
#print axioms matched_unit_rows_give_PPT_decomposition
#print axioms extreme_nonproduct_has_no_matched_unit_rows
end PPTRank
