import Suite.RankV10Injective
import Suite.RankV10FixedBudget
import Suite.RankV10ElementaryNegative

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 3000000

/-- Span of the primed old Gram columns for the same old first space. -/
def primedOldSpan {A B F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup F'] [Module ℂ F'] (Cp : A → B → F') (U : Submodule ℂ A) :
    Submodule ℂ F' :=
  Submodule.span ℂ {v | ∃ a ∈ U, ∃ b, v = Cp a b}

/-- The unused old second directions drop out of BOTH projected maps,
so the actual residual shift does not alter either projected external
test. The primed vanishing follows from the same crossed identity as
the original one, not a separate assumption. -/
theorem primed_unused_second_image_orthogonal
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (h : A) {y : B} (hy : y ∈ zeroFiber C U) :
    Cp h y ∈ (primedOldSpan Cp U)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  unfold primedOldSpan at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,b,rfl⟩ := hv
    exact (orthog_of_product_zero gram (mem_zeroFiber.mp hy a ha) h b).2
  | zero => simp
  | add v w hv hw ihv ihw => simp [inner_add_left,ihv,ihw]
  | smul c v hv ih => simp [inner_smul_left,ih]

/-- Orthogonal block vectors put no mixed terms in their combined
projected squared norm, including after arbitrary complex coefficients. -/
theorem squared_norm_orthogonal_finite_sum
    {ι G : Type*} [Fintype ι]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (v : ι → G) (orth : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) (x : ι → ℂ) :
    ‖∑ i, x i • v i‖^2 = ∑ i, Complex.normSq (x i) * ‖v i‖^2 := by
  classical
  have aux (s : Finset ι) : ‖∑ i ∈ s, x i • v i‖^2 = ∑ i ∈ s, Complex.normSq (x i) * ‖v i‖^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      have ho : ⟪x i • v i, ∑ j ∈ s, x j • v j⟫_ℂ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro j hj
        rw [inner_smul_left, inner_smul_right, orth i j (fun he => his (he ▸ hj)),
          mul_zero, mul_zero]
      have hnorm : ‖x i • v i + ∑ j ∈ s, x j • v j‖^2 =
          ‖x i • v i‖^2 + ‖∑ j ∈ s, x j • v j‖^2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
      rw [hnorm, ih, norm_smul, mul_pow, Complex.sq_norm]
  exact aux Finset.univ

/-- Actual external-block index bound.  Individual witness directions in
the family produce strict commutator tests at a *common injective* slice.
Each external old block must come with its coordinate embedding and
signed Gram identity, and distinct embeddings must satisfy both
off-block orthogonalities. These are structural (not negativity or
genericity) assumptions; the negative test columns and the external
count are constructed, not assumed. -/
theorem external_count_from_nonnormal_coordinate_blocks
    {A B F F' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (gram : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ y, (∀ a, C a y = 0) → y = 0)
    (U : Submodule ℂ A) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d)
    (n : ι → Type*) [∀ i, Fintype (n i)]
    (emb : ∀ i, (n i → ℂ) →ₗ[ℂ] B)
    (M : ∀ i, A →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (hit : ∀ i, ∃ h, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    let D (h : A) := S.orthogonalProjection.toLinearMap.comp (C h)
    let Dp (h : A) := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
    (∀ h i j, i ≠ j → ∀ u v, ⟪D h (emb i u), D h (emb j v)⟫_ℂ = 0 ∧
      ⟪Dp h (emb i u), Dp h (emb j v)⟫_ℂ = 0) →
    (∀ h i v, ‖D h (emb i v)‖^2 - ‖Dp h (emb i v)‖^2 =
      (star v ⬝ᵥ (((M i h)ᴴ * M i h - M i h * (M i h)ᴴ) *ᵥ v)).re) →
    Fintype.card ι + surplus C U ≤ d := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let D (h : A) := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp (h : A) := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  change (∀ h i j, i ≠ j → ∀ u v, ⟪D h (emb i u), D h (emb j v)⟫_ℂ = 0 ∧
      ⟪Dp h (emb i u), Dp h (emb j v)⟫_ℂ = 0) →
    (∀ h i v, ‖D h (emb i v)‖^2 - ‖Dp h (emb i v)‖^2 =
      (star v ⬝ᵥ (((M i h)ᴴ * M i h - M i h * (M i h)ᴴ) *ᵥ v)).re) →
    Fintype.card ι + surplus C U ≤ d
  intro orth block
  obtain ⟨h,hh,hn⟩ := exists_simultaneously_nonnormal_injective C n M
    (exists_injective_ppt_slice C (fun a b => Cp a b) gram fullB) hit
  let V := zeroFiber C U
  obtain ⟨shift,hbudget⟩ := count_negative_external_coordinates_at_injective
    (ι := ι) C (fun a b => Cp a b) gram U Sp h hh d dimE
  have hS (v : V) : D h v = 0 := by
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    exact unused_second_image_orthogonal C _ gram U h v.2
  have hSp (v : V) : Dp h v = 0 := by
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    exact primed_unused_second_image_orthogonal C _ gram U h v.2
  choose v hv using (fun i => nonnormal_negative_matrix_test (M i h) (hn i))
  let a (i : ι) := emb i (v i)
  let δ (i : ι) := ‖D h (a i)‖^2 - ‖Dp h (a i)‖^2
  have neg (i : ι) : δ i < 0 := by simpa only [δ,a,block] using hv i
  let T : (ι → ℂ) →ₗ[ℂ] B :=
    ∑ i, (LinearMap.proj i).smulRight (a i)
  apply hbudget T δ neg
  intro x
  change ‖D h (T x - (shift (T x) : B))‖^2 -
    ‖Dp h (T x - (shift (T x) : B))‖^2 = ∑ i, Complex.normSq (x i) * δ i
  rw [map_sub, map_sub, hS (shift (T x)), hSp (shift (T x)), sub_zero, sub_zero]
  have hT : T x = ∑ i, x i • a i := by
    simp [T, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [hT, map_sum, map_sum]
  simp_rw [map_smul]
  rw [squared_norm_orthogonal_finite_sum (fun i => D h (a i))
      (fun i j hij => (orth h i j hij (v i) (v j)).1),
    squared_norm_orthogonal_finite_sum (fun i => Dp h (a i))
      (fun i j hij => (orth h i j hij (v i) (v j)).2), ← Finset.sum_sub_distrib]
  simp only [δ, mul_sub]

#print axioms primed_unused_second_image_orthogonal
#print axioms squared_norm_orthogonal_finite_sum
#print axioms external_count_from_nonnormal_coordinate_blocks
end PPTRank
