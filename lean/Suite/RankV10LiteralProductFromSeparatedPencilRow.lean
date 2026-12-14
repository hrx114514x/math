import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 2300000
/-- Any nonzero separated coordinate row of the actual homogeneous pencil
produces a literal product in the old Gram matrix range. -/
theorem separated_orthonormal_coordinate_row_gives_literal_product
    {B F : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (e : Basis (Fin n) ℂ B) (f : OrthonormalBasis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (i : Fin (n+1))
    (A : Option (Fin 2) → ℂ) (c : Fin n → ℂ)
    (H : ∀ (z : Option (Fin 2) → ℂ) (j : Fin n),
      LinearMap.toMatrix e f.toBasis (z none • T + z (some 0) • U + z (some 1) • V) i j =
      (z (some 1)-(A none*z none+A (some 0)*z (some 0)))*c j)
    (hspan : Submodule.span ℂ (Set.range (fun p : Option (Fin 2) × Fin n =>
      (Option.elim' T ![U,V] p.1) (e p.2)))=⊤) :
    let C (a : Option (Fin 2)) (j : Fin n) := (Option.elim' T ![U,V] a) (e j)
    let M := actualGramMatrix (fun p : Option (Fin 2) × Fin n => C p.1 p.2)
    ∃ a : Option (Fin 2) → ℂ, ∃ d : Fin n → ℂ,
      let v : Option (Fin 2) × Fin n → ℂ := fun p => a p.1*d p.2
      v≠0 ∧ v∈LinearMap.range M.mulVecLin := by
  classical
  dsimp only
  let C (k : Option (Fin 2)) (j : Fin n) := (Option.elim' T ![U,V] k) (e j)
  let z (k : Option (Fin 2)) : Option (Fin 2) → ℂ := Pi.single k (1:ℂ)
  let a (k : Option (Fin 2)) : ℂ :=
    z k (some 1) - (A none*z k none+A (some 0)*z k (some 0))
  have hrow (k : Option (Fin 2)) (j : Fin n) : ⟪f i,C k j⟫_ℂ=a k*c j := by
    have G := H (z k) j
    simp only [LinearMap.toMatrix_apply,f.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply] at G
    change _ = a k*c j at G
    cases k with
    | none => simpa [z,Pi.single_apply,C] using G
    | some k => fin_cases k <;> simpa [z,Pi.single_apply,C] using G
  have hunit : ⟪f i,f i⟫_ℂ=1 := by
    simpa using (orthonormal_iff_ite.mp f.orthonormal i i)
  have hnz : ∃ k j, a k*c j≠0 := by
    by_cases hz : ∃ k j, a k*c j≠0
    · exact hz
    exfalso
    have hz0 (k : Option (Fin 2)) (j : Fin n) : a k*c j=0 := by
      by_contra hn
      exact hz ⟨k,j,hn⟩
    let R : F →ₗ[ℂ] ℂ := innerSL ℂ (f i)
    have le : Submodule.span ℂ (Set.range (fun p : Option (Fin 2) × Fin n => C p.1 p.2))
        ≤ LinearMap.ker R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨k,j⟩,rfl⟩
      exact LinearMap.mem_ker.mpr ((hrow k j).trans (hz0 k j))
    have hz' : f i ∈ LinearMap.ker R := le (hspan.symm ▸ Submodule.mem_top)
    have hz'' : ⟪f i,f i⟫_ℂ=0 := LinearMap.mem_ker.mp hz'
    rw [hunit] at hz''
    exact one_ne_zero hz''
  exact ⟨fun k => star (a k),fun j => star (c j),
    abstract_product_row_forces_product_in_range C _ rfl (f i) hunit a c hrow hnz⟩
#print axioms separated_orthonormal_coordinate_row_gives_literal_product
end PPTRank
