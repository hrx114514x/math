import Suite.RankV10ExteriorActualAngleSum
namespace PPTRank
open scoped BigOperators InnerProductSpace Classical
set_option maxHeartbeats 4200000
private theorem support_inner_with_orthogonal_projection_re
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (K : Submodule ℂ E) (x : E) :
    Complex.re (inner (𝕜:=ℂ) x (K.orthogonalProjection x:E)) = ‖K.orthogonalProjection x‖^2 := by
  have H := K.orthogonalProjection_inner_eq_zero x (K.orthogonalProjection x:E)
    (K.orthogonalProjection x).2
  rw [inner_sub_left,sub_eq_zero] at H
  rw [H]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (K.orthogonalProjection x : E)


/-- A nonzero vector whose primed old-normal projection is supported
on selected labels forces their actual projective mass to saturate.
This is the geometric half of primed product exclusion. -/
theorem exterior_tight_supported_vector_saturates_mass
    {E J : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J→Submodule ℂ E) (k : J→ℕ) (n : ℕ)
    (hE : Module.finrank ℂ E=n+1)
    (hDim : ∀ j,Module.finrank ℂ (L j)=k j+1)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i,(Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (P : J→Prop) (x : E) (hx : x≠0)
    (hs : ∀ j, ¬P j → (L j).orthogonalProjection x=0)
    (hCap : (∑ j,if P j then k j else 0)≤n) :
    (∑ j,if P j then k j else 0)=n := by
  classical
  let m := Module.finrank ℂ E
  let d (j : J) := Module.finrank ℂ (L j)
  have hT := gram_subspace_exterior_tight_operator_identity L hCross hCount
  have h := congrArg (fun M : E→ₗ[ℂ] E => Complex.re (inner (𝕜:=ℂ) x (M x))) hT
  change Complex.re (inner (𝕜:=ℂ) x (((∑ j, ((d j:ℂ)-1) •
    ((L j).subtype.comp (L j).orthogonalProjection.toLinearMap))) x)) =
    Complex.re (inner (𝕜:=ℂ) x (((m:ℂ)-1) • x)) at h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe,inner_sum,inner_smul_right,map_sum,Complex.mul_re,Complex.sub_re,
    Complex.sub_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,
    sub_zero,zero_mul,support_inner_with_orthogonal_projection_re,inner_self_eq_norm_sq] at h
  have hRe (f : J→ℂ) : (∑ j,f j).re=∑ j,(f j).re :=
    map_sum Complex.reCLM.toLinearMap f Finset.univ
  simp only [hRe,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.natCast_re,
    Complex.natCast_im,Complex.one_re,Complex.one_im,sub_zero,zero_mul,
    support_inner_with_orthogonal_projection_re] at h
  have hi : Complex.re ⟪x,x⟫_ℂ=‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  rw [hi] at h
  change (∑ j, ((d j:ℝ)-1)*‖(L j).orthogonalProjection x‖^2)=((m:ℝ)-1)*‖x‖^2 at h
  have hdm (j : J) : ((d j:ℝ)-1)=(k j:ℝ) := by
    rw [show d j=k j+1 from hDim j]
    push_cast
    ring
  have hmm : ((m:ℝ)-1)=(n:ℝ) := by
    rw [show m=n+1 from hE]
    push_cast
    ring
  simp only [hdm,hmm] at h
  have H : (n:ℝ)*‖x‖^2≤(∑ j,(if P j then (k j:ℝ) else 0))*‖x‖^2 := by
    rw [←h,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hp : P j
    · rw [if_pos hp]
      have hh : ‖(L j).orthogonalProjection x‖≤‖x‖ := by
        have H := ((L j).orthogonalProjection.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (L j).orthogonalProjection_norm_le (norm_nonneg _))
        simpa only [one_mul] using H
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (Nat.cast_nonneg _)
    · rw [if_neg hp,hs j hp]
      simp
  have hk : (n:ℝ)≤(∑ j,(if P j then (k j:ℝ) else 0)) :=
    le_of_not_gt (fun hgt => not_lt_of_ge H (mul_lt_mul_of_pos_right hgt (pow_pos (norm_pos_iff.mpr hx) 2)))
  have Hcast : ((∑ j,if P j then k j else 0):ℝ)=(∑ j,(if P j then (k j:ℝ) else 0)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [←Hcast] at hk
  have k' : n≤∑ j,if P j then k j else 0 := by exact_mod_cast hk
  exact le_antisymm hCap k'
#print axioms exterior_tight_supported_vector_saturates_mass
end PPTRank
