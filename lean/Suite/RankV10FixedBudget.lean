import Suite.RankActualNormalBudget

open scoped InnerProductSpace
namespace PPTRank

section
variable {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- Rank-bound.tex §3: the shifted residual has the correct dimension,
with the shift explicitly linear in the second input for a fixed good
first input. This construction uses the actual old Gram space, not an
assumed residual-correction matrix. -/
theorem actual_rank_residual_shift_at_injective
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (h : A) (hh : Function.Injective (C h)) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (shift : B →ₗ[ℂ] V) (R : Submodule ℂ Sᗮ),
      (∀ b : B, (Sᗮ).orthogonalProjection (C h (b - (shift b : B))) ∈ R) ∧
      Module.finrank ℂ R + surplus C U = d := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  let N : B →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjection.toLinearMap.comp (C h)
  let I : V →ₗ[ℂ] Sᗮ := N.domRestrict V
  have hI (v : V) : ((I v : Sᗮ) : F) = C h v.1 := by
    have hv := unused_second_image_orthogonal C Cp gram U h v.2
    change (Sᗮ.orthogonalProjection (C h v.1) : F) = C h v.1
    exact (Submodule.orthogonalProjection_eq_self_iff).mpr hv
  have inj : Function.Injective I := by
    intro v w he
    apply Subtype.ext
    apply hh
    simpa only [hI] using congrArg (fun a : Sᗮ => a.1) he
  let T := LinearMap.range I
  let eqv : V ≃ₗ[ℂ] T := LinearEquiv.ofInjective I inj
  let shift : B →ₗ[ℂ] V :=
    eqv.symm.toLinearMap.comp (T.orthogonalProjection.toLinearMap.comp N)
  refine ⟨shift,Tᗮ,?_,?_⟩
  · intro b
    have he : I (shift b) = (T.orthogonalProjection (N b) : Sᗮ) := by
      change (eqv (eqv.symm (T.orthogonalProjection (N b))) : Sᗮ) = _
      rw [LinearEquiv.apply_symm_apply]
    change N (b - (shift b : B)) ∈ Tᗮ
    rw [map_sub]
    change N b - I (shift b) ∈ Tᗮ
    rw [he]
    exact T.sub_orthogonalProjection_mem_orthogonal (N b)
  · have hV := eqv.finrank_eq
    have hS := S.finrank_add_finrank_orthogonal
    have hT := T.finrank_add_finrank_orthogonal
    have hB := Submodule.finrank_le V
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp gram) U
    change Module.finrank ℂ B - Module.finrank ℂ V ≤ Module.finrank ℂ S at hl
    change Module.finrank ℂ Tᗮ +
      (Module.finrank ℂ S - (Module.finrank ℂ B - Module.finrank ℂ V)) = d
    omega

end

/-- After the actual old-space residual shift, the diagonal crossed Gram
identity bounds the dimension of every strictly negative subspace of the
projected Gram difference by d−s(U). The primed target may in particular
be its old restricted Gram space, and the rank budget is not an input. -/
theorem projected_negative_index_of_crossgram_at_injective
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (Sp : Submodule ℂ F')
    (h : A) (hh : Function.Injective (C h)) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (shift : B →ₗ[ℂ] V),
      ∀ Neg : Submodule ℂ B,
        (∀ b ∈ Neg, b ≠ 0 →
          ‖S.orthogonalProjection (C h (b - (shift b : B)))‖^2 <
          ‖Sp.orthogonalProjection (Cp h (b - (shift b : B)))‖^2) →
        Module.finrank ℂ Neg + surplus C U ≤ d := by
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  obtain ⟨shift,R,hR,hDim⟩ := actual_rank_residual_shift_at_injective C Cp gram U h hh d dimE
  refine ⟨shift,?_⟩
  let moved : B →ₗ[ℂ] B := LinearMap.id - V.subtype.comp shift
  let output : B →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjection.toLinearMap.comp ((C h).comp moved)
  let N : B →ₗ[ℂ] R := LinearMap.codRestrict R output hR
  let q (b : B) :=
    ‖S.orthogonalProjection (C h (moved b))‖^2 - ‖Sp.orthogonalProjection (Cp h (moved b))‖^2
  have hn (b : B) (hb : N b = 0) : 0 ≤ q b := by
    have h0 : Sᗮ.orthogonalProjection (C h (moved b)) = 0 :=
      congrArg (fun v : R => v.1) hb
    have gramdiag := gram h h (moved b) (moved b)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at gramdiag
    have hnq : ‖C h (moved b)‖^2 = ‖Cp h (moved b)‖^2 := by exact_mod_cast gramdiag.symm
    have ha := Submodule.norm_sq_eq_add_norm_sq_projection (C h (moved b)) S
    have hp := Submodule.norm_sq_eq_add_norm_sq_projection (Cp h (moved b)) Sp
    rw [h0, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at ha
    change 0 ≤ ‖S.orthogonalProjection (C h (moved b))‖^2 -
      ‖Sp.orthogonalProjection (Cp h (moved b))‖^2
    rw [← ha, hnq, hp, add_sub_cancel_left]
    positivity
  intro Neg hneg
  have hN : ∀ b ∈ Neg, b ≠ 0 → q b < 0 := by
    intro b hb hz
    exact sub_neg.mpr (hneg b hb hz)
  have hle := negative_subspace_le_residual_dimension Neg N q hn hN
  omega

/-- Each independent external-coordinate negativity test consumes an
actual residual dimension. The input asserts the signed Gram difference
has the displayed diagonal form on the span of the proposed test columns.
Independence need not be assumed: it is forced by the strict coefficients. -/
theorem count_negative_external_coordinates_at_injective
    {A B F F' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (Sp : Submodule ℂ F')
    (h : A) (hh : Function.Injective (C h)) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (shift : B →ₗ[ℂ] V),
      ∀ (T : (ι → ℂ) →ₗ[ℂ] B) (δ : ι → ℝ), (∀ i, δ i < 0) →
        (∀ x, ‖S.orthogonalProjection (C h (T x - (shift (T x) : B)))‖^2 -
          ‖Sp.orthogonalProjection (Cp h (T x - (shift (T x) : B)))‖^2 =
          ∑ i, Complex.normSq (x i) * δ i) →
        Fintype.card ι + surplus C U ≤ d := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  obtain ⟨shift, hbudget⟩ :=
    projected_negative_index_of_crossgram_at_injective C Cp gram U Sp h hh d dimE
  refine ⟨shift,?_⟩
  intro T δ hδ hdiag
  let q (b : B) :=
    ‖S.orthogonalProjection (C h (b - (shift b : B)))‖^2 -
      ‖Sp.orthogonalProjection (Cp h (b - (shift b : B)))‖^2
  have hzero : q 0 = 0 := by
    have hc : Cp h 0 = 0 := (paired_zeros gram h 0).mp (map_zero (C h))
    simp [q,hc]
  have hstrict (x : ι → ℂ) (hx : x ≠ 0) : q (T x) < 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    have heq : q (T x) = ∑ i, Complex.normSq (x i) * δ i := hdiag x
    have hs : (∑ i : ι, Complex.normSq (x i) * δ i) < ∑ _i : ι, (0:ℝ) :=
      Finset.sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (hδ i).le)
        ⟨i,Finset.mem_univ i, mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hi) (hδ i)⟩
    simpa only [heq, Finset.sum_const_zero] using hs
  have hinT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply Classical.byContradiction
    intro hk
    have ht := hstrict x hk
    rw [LinearMap.mem_ker.mp hx,hzero] at ht
    exact (lt_irrefl (0:ℝ)) ht
  have hfin := (LinearEquiv.ofInjective T hinT).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hfin
  rw [hfin]
  apply hbudget (LinearMap.range T)
  intro b hb hb0
  obtain ⟨x,rfl⟩ := hb
  have hx : x ≠ 0 := fun he => hb0 (by simp [he])
  exact sub_neg.mp (hstrict x hx)

#print axioms actual_rank_residual_shift_at_injective
#print axioms projected_negative_index_of_crossgram_at_injective
#print axioms count_negative_external_coordinates_at_injective
end PPTRank
