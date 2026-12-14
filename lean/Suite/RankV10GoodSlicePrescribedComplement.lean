import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- The exact whole-row representation determines the old scalar
block, not only a chosen normalizing entry. -/
theorem normalized_pure_block_matrix_old_value_is_scalar
    {A B E n : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (l : U →ₗ[ℂ] ℂ)
    (emb : EuclideanSpace ℂ n →ₗ[ℂ] B) (P : B →ₗ[ℂ] EuclideanSpace ℂ n)
    (hP : ∀ x, P (emb x)=x) (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] E)
    (old : ∀ (a : U) x, C a (emb x)=l a • J x)
    (M : A →ₗ[ℂ] Matrix n n ℂ)
    (row : ∀ a b v, ⟪J v,C a b⟫_ℂ=⟪v,Matrix.toEuclideanLin (M a) (P b)⟫_ℂ) :
    ∀ a : U, M a=l a • (1:Matrix n n ℂ) := by
  intro a
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  have H := row a (emb y) z
  rw [hP,old,inner_smul_right,LinearIsometry.inner_map_map] at H
  have ho : Matrix.toEuclideanLin (1 : Matrix n n ℂ) y=y := by simp [Matrix.toEuclideanLin_apply]
  rw [map_smul,LinearMap.smul_apply,ho,inner_smul_right]
  exact H.symm

/-- Adding any scalar matrix leaves the self-commutator unchanged. -/
theorem matrix_self_commutator_add_scalar
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (c : ℂ) :
    (M+c • (1 : Matrix n n ℂ))ᴴ*(M+c • (1:Matrix n n ℂ)) -
      (M+c • (1:Matrix n n ℂ))*(M+c • (1:Matrix n n ℂ))ᴴ =
      Mᴴ*M-M*Mᴴ := by
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,smul_smul]
  rw [mul_comm c (star c)]
  abel

/-- A common good added first row can be chosen in the *prescribed*
first complement, with the source-required injection only on the old
second zero fiber. Scalar old additions cannot change any external
nonnormality test. -/
theorem exists_good_in_first_complement_for_external_classes
    {A B E E' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (U H : Submodule ℂ A) (comp : IsCompl U H)
    (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (M : ∀ i, A →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (l : ι → U →ₗ[ℂ] ℂ)
    (scalar : ∀ i (u : U), M i u=l i u • 1)
    (hit : ∀ i, ∃ a, (M i a)ᴴ*M i a ≠ M i a*(M i a)ᴴ) :
    ∃ h : H, Function.Injective (fun b : zeroFiber C U => C h b) ∧
      ∀ i, (M i h)ᴴ*M i h ≠ M i h*(M i h)ᴴ := by
  obtain ⟨a,ha,hN⟩ := exists_simultaneously_nonnormal_injective C n M
    (exists_injective_ppt_slice C Cp g fullB) hit
  obtain ⟨u,h,he,_⟩ := Submodule.existsUnique_add_of_isCompl comp a
  refine ⟨h,?_,?_⟩
  · intro x y hx
    apply Subtype.ext
    apply ha
    rw [←he,map_add,LinearMap.add_apply,LinearMap.add_apply,
      mem_zeroFiber.mp x.2 u u.2,mem_zeroFiber.mp y.2 u u.2,zero_add,zero_add]
    exact hx
  · intro i hN'
    have H := hN i
    have hEq : M i a=M i (h:A)+l i u • 1 := by
      rw [←he,map_add,scalar,add_comm]
    have hZero := matrix_self_commutator_add_scalar (M i (h:A)) (l i u)
    rw [←hEq,hN',sub_self] at hZero
    exact H (sub_eq_zero.mp hZero)

#print axioms normalized_pure_block_matrix_old_value_is_scalar
#print axioms matrix_self_commutator_add_scalar
#print axioms exists_good_in_first_complement_for_external_classes

end PPTRank
