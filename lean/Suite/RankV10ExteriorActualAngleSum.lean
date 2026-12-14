import Suite.RankV10GramExteriorTightOperator
import Suite.RankV10RankOneSquareNormTrace

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2600000

private theorem inner_with_orthogonal_projection_re
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (K : Submodule ℂ E) (x : E) :
    Complex.re (inner (𝕜:=ℂ) x (K.orthogonalProjection x:E)) = ‖K.orthogonalProjection x‖^2 := by
  have H := K.orthogonalProjection_inner_eq_zero x (K.orthogonalProjection x:E)
    (K.orthogonalProjection x).2
  rw [inner_sub_left,sub_eq_zero] at H
  rw [H]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (K.orthogonalProjection x : E)

/-- The actual matrix angle identity for the component family.
After taking the trace on component i, each rank-one cross
projection contributes exactly its squared operator norm. -/
theorem gram_subspace_occupied_direction_angle_sum
    {E J : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2)
    (i : J) :
    (∑ j ∈ Finset.univ.erase i, ((Module.finrank ℂ (L j):ℝ)-1) *
      ‖(L j).orthogonalProjection.comp (L i).subtypeL‖^2) =
      ((Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ))*(Module.finrank ℂ (L i):ℝ) := by
  classical
  let n := Module.finrank ℂ E
  let k (j : J) := Module.finrank ℂ (L j)
  let b := stdOrthonormalBasis ℂ (L i)
  let P (j : J) := (L j).orthogonalProjection.comp (L i).subtypeL
  let S (j : J) := ∑ a : Fin (k i), ‖P j (b a)‖^2
  have hT := gram_subspace_exterior_tight_operator_identity L hCross hCount
  have hBN (a : Fin (k i)) : ‖(b a : L i)‖ = 1 := b.orthonormal.norm_eq_one a
  have hp (a : Fin (k i)) :
      (∑ j, ((k j:ℝ)-1) * ‖P j (b a)‖^2) = (n:ℝ)-1 := by
    let x : E := (b a : L i)
    have h := congrArg (fun M : E →ₗ[ℂ] E => Complex.re (inner (𝕜:=ℂ) x (M x))) hT
    change Complex.re (inner (𝕜:=ℂ) x (((∑ j, ((k j:ℂ)-1) •
      ((L j).subtype.comp (L j).orthogonalProjection.toLinearMap))) x)) =
      Complex.re (inner (𝕜:=ℂ) x (((n:ℂ)-1) • x)) at h
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe,inner_sum,inner_smul_right,map_sum,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,
      sub_zero,zero_mul,inner_with_orthogonal_projection_re,inner_self_eq_norm_sq] at h
    have hRe (f : J→ℂ) : (∑ j,f j).re=∑ j,(f j).re :=
      map_sum Complex.reCLM.toLinearMap f Finset.univ
    simp only [hRe,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.natCast_re,
      Complex.natCast_im,Complex.one_re,Complex.one_im,sub_zero,zero_mul,
      inner_with_orthogonal_projection_re] at h
    have hi : Complex.re (inner (𝕜:=ℂ) x x) = ‖x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜:=ℂ) x
    rw [hi] at h
    change (∑ j, ((k j:ℝ)-1) * ‖P j (b a)‖^2) = ((n:ℝ)-1) * ‖(b a : L i)‖^2 at h
    simpa only [hBN,pow_one,one_pow,mul_one] using h
  have hTot : (∑ j, ((k j:ℝ)-1)*S j) = ((n:ℝ)-1)*(k i:ℝ) := by
    unfold S
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hSelf : S i = (k i:ℝ) := by
    have hP (a : Fin (k i)) : P i (b a) = b a :=
      (L i).orthogonalProjection_mem_subspace_eq_self (b a)
    simp only [S,hP,hBN,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hOff (j : J) (hj : j ∈ Finset.univ.erase i) : S j = ‖P j‖^2 :=
    rank_one_operator_basis_square_sum_eq_norm_square (P j) b (hCross i j (Ne.symm (Finset.ne_of_mem_erase hj)))
  have hErase := Finset.sum_erase_add (s := (Finset.univ : Finset J))
    (fun j => ((k j:ℝ)-1)*S j) (Finset.mem_univ i)
  dsimp only at hErase
  rw [hSelf,hTot] at hErase
  change (∑ j ∈ Finset.univ.erase i, ((k j:ℝ)-1)*‖P j‖^2) = ((n:ℝ)-(k i:ℝ))*(k i:ℝ)
  have he : (∑ j ∈ Finset.univ.erase i, ((k j:ℝ)-1)*‖P j‖^2) =
      ∑ j ∈ Finset.univ.erase i, ((k j:ℝ)-1)*S j := by
    exact Finset.sum_congr rfl (fun j hj => by rw [hOff j hj])
  rw [he]
  linarith

#print axioms gram_subspace_occupied_direction_angle_sum
end PPTRank
