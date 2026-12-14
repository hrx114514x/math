import Suite.RankV10MatrixSplit
import Suite.RankV10NormalizeMatched

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2000000

/-- Literal Gram matrix of any finite family of vectors in an abstract
complex inner-product target. No artificial ambient dimension is added. -/
noncomputable def actualGramMatrix {I E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : I → E) : Matrix I I ℂ :=
  Matrix.of fun i j => ⟪f i, f j⟫_ℂ

theorem actualGramMatrix_psd {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : I → E) : (actualGramMatrix f).PosSemidef := by
  classical
  refine ⟨?_,fun x => ?_⟩
  · apply Matrix.ext
    intro i j
    change star ⟪f j, f i⟫_ℂ = ⟪f i, f j⟫_ℂ
    exact inner_conj_symm _ _
  · have he : star x ⬝ᵥ (actualGramMatrix f *ᵥ x) =
        ⟪∑ i, x i • f i, ∑ i, x i • f i⟫_ℂ := by
      simp only [actualGramMatrix, Matrix.mulVec, dotProduct, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, starRingEnd_apply, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,inner_self_eq_norm_sq_to_K]
    change (0:ℂ) ≤ (‖∑ i, x i • f i‖ : ℂ)^2
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg ‖∑ i, x i • f i‖)

private theorem remove_row_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u x y : E) (hu : ⟪u,u⟫_ℂ=1) (p q : ℂ) (hp : ⟪u,x⟫_ℂ=p) (hq : ⟪u,y⟫_ℂ=q) :
    ⟪x-p • u,y-q • u⟫_ℂ = ⟪x,y⟫_ℂ-star p*q := by
  have hh : ⟪x,u⟫_ℂ = star p := by rw [←inner_conj_symm,hp]; rfl
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    hu,hp,hq,hh,mul_one,starRingEnd_apply]
  ring

/-- Cone extremality rules out matched product rows even in the actual
rank-sized Gram spaces. The residual condition allows witnesses not
yet normalized; a common normalization is constructed algebraically. -/
theorem extreme_nonproduct_excludes_abstract_matched_rows
    {A B F F' : Type*} [Fintype A] [Fintype B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A → B → F) (Cp : A → B → F')
    (gram : CrossGram C Cp)
    (M : Matrix (A × B) (A × B) ℂ)
    (hM : M = actualGramMatrix (fun i : A × B => C i.1 i.2))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (nonproduct : ∀ (a : A → ℂ) (b : B → ℂ) (c : ℂ), M ≠ c • productRowGram a b)
    (u : F) (up : F') (a : A → ℂ) (b : B → ℂ)
    (hrow : ∀ i j, ⟪u,C i j⟫_ℂ = a i*b j)
    (hrowp : ∀ i j, ⟪up,Cp i j⟫_ℂ = star (a i)*b j)
    (nonzero : ∃ i j, a i*b j ≠ 0)
    (res : CrossGram (fun i j => C i j - (a i*b j) • u)
      (fun i j => Cp i j - (star (a i)*b j) • up)) : False := by
  classical
  obtain ⟨v,vp,q,hv,hvp,hne,row,rowp⟩ :=
    normalize_matched_compatible_rows gram u up a b nonzero hrow hrowp res
  let Cr (i j) := C i j - (q i*b j) • v
  let Cpr (i j) := Cp i j - (star (q i)*b j) • vp
  let Y := productRowGram q b
  let Z := actualGramMatrix (fun p : A × B => Cr p.1 p.2)
  let Zp := actualGramMatrix (fun p : A × B => Cpr p.1 p.2)
  have hcross : CrossGram Cr Cpr := matched_product_row_split gram _ _ hv hvp q b row rowp
  have hzpt : partialFirst Z = Zp := by
    apply Matrix.ext
    intro i j
    exact (hcross i.1 j.1 i.2 j.2).symm
  have hsum : Y+Z=M := by
    rw [hM]
    apply Matrix.ext
    intro i j
    change star (q i.1*b i.2)*(q j.1*b j.2) + ⟪Cr i.1 i.2,Cr j.1 j.2⟫_ℂ =
      ⟪C i.1 i.2,C j.1 j.2⟫_ℂ
    dsimp only [Cr]
    rw [remove_row_inner v _ _ hv _ _ (row i.1 i.2) (row j.1 j.2)]
    ring
  have hYp : (partialFirst Y).PosSemidef := by
    rw [show partialFirst Y = productRowGram (fun i => star (q i)) b from partialFirst_productRowGram _ _]
    exact productRowGram_psd _ _
  have hZp : (partialFirst Z).PosSemidef := by rw [hzpt]; exact actualGramMatrix_psd _
  obtain ⟨r,_,hr⟩ := extreme Y Z hsum (productRowGram_psd q b) hYp (actualGramMatrix_psd _) hZp
  obtain ⟨i,j,hij⟩ := hne
  have hY : Y ≠ 0 := by
    intro he
    have h0 := congrArg (fun D : Matrix (A × B) (A × B) ℂ => D (i,j) (i,j)) he
    exact mul_ne_zero (by simpa using hij) hij h0
  have hr0 : (r:ℂ) ≠ 0 := by
    intro hz
    exact hY (by simpa [hz] using hr)
  apply nonproduct q b ((r:ℂ)⁻¹)
  change M = ((r:ℂ)⁻¹) • Y
  rw [hr,smul_smul,inv_mul_cancel₀ hr0,one_smul]

#print axioms actualGramMatrix_psd
#print axioms extreme_nonproduct_excludes_abstract_matched_rows
end PPTRank
