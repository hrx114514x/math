import Suite.RankV10AbstractGramCone

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank

/-- A genuine nonzero tensor-product vector in the actual Gram matrix range is
represented by a nonzero Gram vector whose scalar row factors on all inputs. -/
theorem product_in_gram_range_gives_row
    {A B E I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (e : Basis I ℂ A) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin) :
    ∃ (u : E) (lam : A →ₗ[ℂ] ℂ) (beta : B →ₗ[ℂ] ℂ),
      u ≠ 0 ∧ ∀ a b, ⟪u,C a b⟫_ℂ = lam a * beta b := by
  classical
  obtain ⟨z,hz⟩ := hr
  let u : E := ∑ ij : I × J, z ij • C (e ij.1) (f ij.2)
  have hurow (ij : I × J) : ⟪C (e ij.1) (f ij.2),u⟫_ℂ = x ij.1 * y ij.2 := by
    have hh := congrFun hz ij
    simp only [u, inner_sum, inner_smul_right, actualGramMatrix, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply] at *
    simpa only [mul_comm] using hh
  have hu : u ≠ 0 := by
    intro h
    apply hn
    funext ij
    simpa only [h,inner_zero_right] using (hurow ij).symm
  let lam : A →ₗ[ℂ] ℂ := e.constr ℂ (fun i => star (x i))
  let beta : B →ₗ[ℂ] ℂ := f.constr ℂ (fun j => star (y j))
  have hb (i : I) (j : J) : ⟪u,C (e i) (f j)⟫_ℂ = lam (e i) * beta (f j) := by
    rw [← inner_conj_symm u,hurow (i,j)]
    simp only [lam,beta,Basis.constr_basis,starRingEnd_apply,star_mul]
    exact mul_comm _ _
  refine ⟨u,lam,beta,hu,fun a b => ?_⟩
  have hb' (i : I) : ((innerSL ℂ u).toLinearMap.comp (C (e i))) = lam (e i) • beta :=
    f.ext fun j => hb i j
  have ha' : ((innerSL ℂ u).toLinearMap.comp (C.flip b)) = beta b • lam := by
    apply e.ext
    intro i
    have hh := DFunLike.congr_fun (hb' i) b
    change ⟪u,C (e i) b⟫_ℂ = lam (e i) * beta b at hh
    change ⟪u,C (e i) b⟫_ℂ = beta b * lam (e i)
    simpa only [mul_comm] using hh
  have hh := DFunLike.congr_fun ha' a
  change ⟪u,C a b⟫_ℂ = beta b * lam a at hh
  simpa only [mul_comm] using hh

#print axioms product_in_gram_range_gives_row
end PPTRank
