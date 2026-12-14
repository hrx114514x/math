import Suite.RankV10MaximalMinorSyzygy

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2300000

/-- A literal injective tall matrix has a nonzero maximal minor. In
the codimension-one case an additional column outside its range gives
an invertible augmentation, whose Laplace expansion witnesses a minor. -/
theorem injective_tall_matrix_has_actual_nonzero_maximal_minor
    {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) ℂ) (hA : Function.Injective A.mulVec) :
    ∃ j : Fin (n+1), (A.submatrix j.succAbove id).det ≠ 0 := by
  classical
  classical
  let R := LinearMap.range A.mulVecLin
  have hR : R < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have hd := (LinearEquiv.ofInjective A.mulVecLin hA).finrank_eq
    change Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℂ R at hd
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_fin] at hd
    omega
  obtain ⟨b,_,hb⟩ := SetLike.exists_of_lt hR
  let M := augmentColumn A b
  have hM : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    let v (j : Fin n) := w j.succ
    have he (i : Fin (n+1)) : b i * w 0 + (A *ᵥ v) i = 0 := by
      have hh := congrFun hw i
      simpa only [M,augmentColumn,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,v,Pi.zero_apply] using hh
    have h0 : w 0 = 0 := by
      by_contra hn
      apply hb
      refine ⟨-(w 0)⁻¹ • v,?_⟩
      funext i
      have h' : (A *ᵥ v) i = -(b i * w 0) := eq_neg_of_add_eq_zero_right (he i)
      change (A.mulVecLin (-(w 0)⁻¹ • v)) i = b i
      rw [map_smul]
      change -(w 0)⁻¹ * (A *ᵥ v) i = b i
      rw [h']
      field_simp
    have hv : A *ᵥ v = 0 := by
      funext i
      simpa only [h0,mul_zero,zero_add] using he i
    have hv' : v = 0 := hA (by simpa using hv)
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun hv' j
  have hdM : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hM)).ne_zero
  apply Classical.byContradiction
  intro h
  push_neg at h
  apply hdM
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_eq_zero
  intro i _
  have he : M.submatrix i.succAbove Fin.succ = A.submatrix i.succAbove id := by ext; rfl
  rw [he,h,mul_zero]

#print axioms injective_tall_matrix_has_actual_nonzero_maximal_minor
end PPTRank
