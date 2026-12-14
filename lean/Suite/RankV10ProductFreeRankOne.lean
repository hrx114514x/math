import Suite.RankV10ProductRange
import Suite.RankV10AbstractGramCone
import Suite.RankV10RankOneProduct
import Suite.RankV10PrimedAntilinear

open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 1600000

/-- A unit product row in the actual abstract Gram factor already
forces a nonzero product in the full matrix range; neither extremality
nor any hypothesis on the primed remainder is needed for this conclusion. -/
theorem abstract_product_row_forces_product_in_range
    {A B F : Type*} [Fintype A] [Fintype B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (C : A → B → F)
    (M : Matrix (A × B) (A × B) ℂ)
    (hM : M = actualGramMatrix (fun i : A × B => C i.1 i.2))
    (u : F) (hu : ⟪u,u⟫_ℂ = 1)
    (a : A → ℂ) (b : B → ℂ)
    (row : ∀ i j, ⟪u,C i j⟫_ℂ = a i*b j)
    (hnz : ∃ i j, a i*b j ≠ 0) :
    let z : A × B → ℂ := fun i => star (a i.1)*star (b i.2)
    z ≠ 0 ∧ z ∈ LinearMap.range M.mulVecLin := by
  let f (i : A × B) := C i.1 i.2 - (a i.1*b i.2) • u
  let R := actualGramMatrix f
  have hR : R.PosSemidef := actualGramMatrix_psd f
  have he : productRowGram a b + R = M := by
    rw [hM]
    apply Matrix.ext
    intro i j
    change star (a i.1*b i.2)*(a j.1*b j.2) +
      ⟪C i.1 i.2 - (a i.1*b i.2) • u,C j.1 j.2 - (a j.1*b j.2) • u⟫_ℂ =
      ⟪C i.1 i.2,C j.1 j.2⟫_ℂ
    have hC : ⟪C i.1 i.2,u⟫_ℂ = star (a i.1*b i.2) := by
      rw [←inner_conj_symm,row]
      rfl
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,row,hu,hC,
      mul_one,starRingEnd_apply]
    ring
  exact product_projector_summand_has_product_in_range a b R M hR he hnz

/-- The product-free core obstruction used in three-by-n.tex is truly
independent of extremality: a normalized rank-one second slice gives
an actual product direction of the original matrix's Gram range.
The scalar rank-one factor is an explicit premise, to be obtained
from finrank one (as in RankV10ExcludeRankOne). -/
theorem second_rank_one_slice_forces_product_in_range
    {A B A₀ B₀ F F' : Type*} [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B)
    (M : Matrix (A₀ × B₀) (A₀ × B₀) ℂ)
    (hM : M = actualGramMatrix (fun i : A₀ × B₀ => C (aBasis i.1) (bBasis i.2)))
    (a₀ : A) (b₀ : B) (lam : A →ₗ[ℂ] ℂ) (hA : lam a₀ = 1) (hnz : C a₀ b₀ ≠ 0)
    (hrow : ∀ a, C a b₀ = lam a • C a₀ b₀) :
    ∃ (a : A₀ → ℂ) (b : B₀ → ℂ),
      (fun i : A₀ × B₀ => a i.1*b i.2) ≠ 0 ∧
      (fun i : A₀ × B₀ => a i.1*b i.2) ∈ LinearMap.range M.mulVecLin := by
  classical
  obtain ⟨cs,cm⟩ := primed_sub_and_conj_smul_of_crossgram C Cp gram
  obtain ⟨u,up,r,hu,hup,hr,ro,rp,res⟩ :=
    rank_one_second_slice_gives_matched_product_rows C Cp gram cs cm a₀ b₀ lam hA hnz hrow
  obtain ⟨i,hi⟩ : ∃ i, lam (aBasis i) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have h0 : lam=0 := aBasis.ext fun i => not_ne_iff.mp fun h => hh ⟨i,h⟩
    simp [h0] at hA
  let rr : B →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C a₀)
  have he (b : B) : rr b = r b := by
    change ⟪u,C a₀ b⟫_ℂ = r b
    rw [ro,hA,one_mul]
  obtain ⟨j,hj⟩ : ∃ j, r (bBasis j) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have h0 : rr=0 := bBasis.ext fun j => by
      change rr (bBasis j)=0
      rw [he]
      exact not_ne_iff.mp fun h => hh ⟨j,h⟩
    exact hr (by rw [← he,h0,LinearMap.zero_apply])
  refine ⟨fun i => star (lam (aBasis i)),fun j => star (r (bBasis j)),?_⟩
  exact abstract_product_row_forces_product_in_range
    (fun x y => C (aBasis x) (bBasis y)) M hM u hu
    (fun x => lam (aBasis x)) (fun y => r (bBasis y))
    (fun x y => ro (aBasis x) (bBasis y)) ⟨i,j,mul_ne_zero hi hj⟩

#print axioms abstract_product_row_forces_product_in_range
#print axioms second_rank_one_slice_forces_product_in_range
end PPTRank
