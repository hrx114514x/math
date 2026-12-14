import Suite.RankV10AbstractGramCone
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped Matrix InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 2000000

/-- In an abstract complex Gram system, the literal Gram matrix has
precisely the dimension of its column vector span, including in
rank-deficient ambient targets. -/
theorem matrix_gram_range_finrank_eq_column_span
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : I → E) :
    Module.finrank ℂ (LinearMap.range (actualGramMatrix f).mulVecLin) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  let T := Fintype.linearCombination ℂ f
  let G := (actualGramMatrix f).mulVecLin
  have row (x : I → ℂ) (i : I) : (G x) i = ⟪f i,T x⟫_ℂ := by
    simp only [G,T,actualGramMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Fintype.linearCombination_apply,inner_sum,inner_smul_right,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have hker : LinearMap.ker G = LinearMap.ker T := by
    apply le_antisymm
    · intro x hx
      have hG : G x = 0 := LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      apply (@inner_self_eq_zero ℂ _ _ _ _).mp
      rw [show T x = ∑ i, x i • f i by simp [T,Fintype.linearCombination_apply] at *]
      have hz (j : I) : ⟪f j,∑ i, x i • f i⟫_ℂ = 0 := by
        rw [← show T x = ∑ i, x i • f i by simp [T,Fintype.linearCombination_apply], ← row,
          hG, Pi.zero_apply]
      simp [sum_inner,inner_smul_left,hz]
    · intro x hx
      apply LinearMap.mem_ker.mpr
      funext i
      rw [row,LinearMap.mem_ker.mp hx,inner_zero_right,Pi.zero_apply]
  have hG := G.finrank_range_add_finrank_ker
  have hT := T.finrank_range_add_finrank_ker
  rw [hker] at hG
  change Module.finrank ℂ (LinearMap.range G) = Module.finrank ℂ (Submodule.span ℂ (Set.range f))
  rw [← Fintype.range_linearCombination]
  change Module.finrank ℂ (LinearMap.range G) = Module.finrank ℂ (LinearMap.range T)
  omega

/-- Appending projected rows and genuinely new residual rows produces
an exact Gram rank increment, not merely an upper bound. This is the
linear-algebra content of equation (coreincrement) in four-core-two.tex. -/
theorem inner_gram_rank_increment
    {I J E R : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (old : I → E) (added : J → E) (residual : J → R)
    (hOld : Submodule.span ℂ (Set.range old) = ⊤)
    (hRes : Submodule.span ℂ (Set.range residual) = ⊤) :
    let f : I ⊕ J → WithLp 2 (E × R) :=
      Sum.elim (fun i => (WithLp.equiv 2 (E × R)).symm (old i,0))
        (fun j => (WithLp.equiv 2 (E × R)).symm (added j,residual j))
    Module.finrank ℂ (LinearMap.range (actualGramMatrix f).mulVecLin) =
      Module.finrank ℂ (LinearMap.range (actualGramMatrix old).mulVecLin) +
        Module.finrank ℂ (LinearMap.range (actualGramMatrix residual).mulVecLin) := by
  classical
  dsimp only
  rw [matrix_gram_range_finrank_eq_column_span,matrix_gram_range_finrank_eq_column_span,
    matrix_gram_range_finrank_eq_column_span,hOld,hRes,finrank_top,finrank_top]
  let f : I ⊕ J → WithLp 2 (E × R) :=
    Sum.elim (fun i => (WithLp.equiv 2 (E × R)).symm (old i,0))
      (fun j => (WithLp.equiv 2 (E × R)).symm (added j,residual j))
  let e : (E × R) ≃ₗ[ℂ] WithLp 2 (E × R) := (WithLp.linearEquiv 2 ℂ (E × R)).symm
  let S := Submodule.span ℂ (Set.range f)
  have oldIn (y : E) : e (y,0) ∈ S := by
    have hy : y ∈ Submodule.span ℂ (Set.range old) := by rw [hOld]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact Submodule.subset_span ⟨Sum.inl i,rfl⟩
    | zero => simpa using S.zero_mem
    | add x y hx hy ihx ihy =>
      have h := S.add_mem ihx ihy
      rw [← map_add] at h
      simpa using h
    | smul c x hx ih =>
      have h := S.smul_mem c ih
      rw [← map_smul] at h
      simpa using h
  have resIn (y : R) : e (0,y) ∈ S := by
    have hy : y ∈ Submodule.span ℂ (Set.range residual) := by rw [hRes]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      have hag : e (added j,residual j) ∈ S := Submodule.subset_span ⟨Sum.inr j,rfl⟩
      have hp := S.sub_mem hag (oldIn (added j))
      rw [← map_sub] at hp
      simpa using hp
    | zero => simpa using S.zero_mem
    | add x y hx hy ihx ihy =>
      have h := S.add_mem ihx ihy
      rw [← map_add] at h
      simpa using h
    | smul c x hx ih =>
      have h := S.smul_mem c ih
      rw [← map_smul] at h
      simpa using h
  have hS : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    have h := S.add_mem (oldIn a) (resIn b)
    rw [← map_add] at h
    simpa using h
  change Module.finrank ℂ S = _
  rw [hS,finrank_top,← e.finrank_eq,Module.finrank_prod]

/-- The actual projected inner Gram correction must vanish as a
matrix, once a separate upper rank comparison shows no increment.
Uses the exact Gram rank increment, including the rank of the
residual correction rather than its ambient dimension. -/
theorem inner_residual_gram_zero_of_no_increment
    {I J E R : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (old : I → E) (added : J → E) (residual : J → R)
    (hOld : Submodule.span ℂ (Set.range old) = ⊤)
    (hRes : Submodule.span ℂ (Set.range residual) = ⊤) :
    let f : I ⊕ J → WithLp 2 (E × R) :=
      Sum.elim (fun i => (WithLp.equiv 2 (E × R)).symm (old i,0))
        (fun j => (WithLp.equiv 2 (E × R)).symm (added j,residual j))
    Module.finrank ℂ (LinearMap.range (actualGramMatrix f).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range (actualGramMatrix old).mulVecLin) →
    actualGramMatrix residual = 0 := by
  dsimp only
  intro h
  have hi := inner_gram_rank_increment old added residual hOld hRes
  dsimp only at hi
  rw [hi] at h
  have hr : Module.finrank ℂ (LinearMap.range (actualGramMatrix residual).mulVecLin) = 0 := by omega
  rw [matrix_gram_range_finrank_eq_column_span] at hr
  have hs := Submodule.finrank_eq_zero.mp hr
  have h0 (j : J) : residual j = 0 := by
    have hmem : residual j ∈ Submodule.span ℂ (Set.range residual) :=
      Submodule.subset_span ⟨j,rfl⟩
    simpa only [hs,Submodule.mem_bot] using hmem
  apply Matrix.ext
  intro i j
  change ⟪residual i,residual j⟫_ℂ = 0
  simp [h0]

#print axioms matrix_gram_range_finrank_eq_column_span
#print axioms inner_gram_rank_increment
#print axioms inner_residual_gram_zero_of_no_increment
end PPTRank
