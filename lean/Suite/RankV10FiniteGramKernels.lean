import Suite.RankV10KernelUpperSemicontinuity

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2400000

private theorem normalize_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) (hv : v ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ t • v ∈ Metric.sphere (0:V) 1 := by
  let t : ℂ := (↑‖v‖ : ℂ)⁻¹
  refine ⟨t,inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hv)),?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,show ‖t‖ = ‖v‖⁻¹ by
    simp only [t,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)],
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Actual finite enumeration of the first kernels of a crossed Gram pair in
arbitrary finite dimensions. Compactness provides finitely many local upper
containers after removing the common second kernel; restriction to each
proper container decreases the first dimension. -/
theorem finite_crossed_gram_first_kernels_of_dim (n : ℕ) :
    ∀ {A B E E' : Type*}
      [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
      [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E'),
      CrossGram (fun a b => C a b) Cp → Module.finrank ℂ A = n →
      ∃ t : Finset (Submodule ℂ A), ∀ b : B, LinearMap.ker (C.flip b) ∈ t := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B E E' _ _ _ _ _ _ _ _ _ _ _ C Cp g hn
    let V := zeroFiber C (⊤ : Submodule ℂ A)
    obtain ⟨W,hW⟩ := Submodule.exists_isCompl V
    letI : ProperSpace W := FiniteDimensional.proper_rclike ℂ W
    let S : Set W := Metric.sphere 0 1
    let T (p : S) := LinearMap.ker (C.flip ((p.1 : W) : B))
    have hu (p : S) : (p.1 : W) ≠ 0 := by
      have hnorm : ‖(p.1 : W)‖ = 1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using p.2
      intro he
      rw [he,norm_zero] at hnorm
      norm_num at hnorm
    have hp (p : S) : T p < ⊤ := by
      apply lt_of_le_of_ne le_top
      intro he
      have hv : ((p.1 : W) : B) ∈ V := by
        apply mem_zeroFiber.mpr
        intro a _
        have ha : a ∈ T p := he.symm ▸ Submodule.mem_top
        exact ha
      exact hu p (Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ hv p.1.2))
    have hlocal (p : S) : ∃ O : Set W, IsOpen O ∧ p.1 ∈ O ∧
        ∀ w ∈ O, LinearMap.ker (C.flip (w:B)) ≤ T p := by
      obtain ⟨O,hO,hpO,hk⟩ := crossed_gram_first_kernels_locally_contained C Cp g (p.1:B)
      exact ⟨Subtype.val ⁻¹' O,hO.preimage continuous_subtype_val,hpO,fun w hw => hk w hw⟩
    choose O ho hpo hok using hlocal
    have hcover : S ⊆ ⋃ p : S, O p := fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w,hw⟩,hpo ⟨w,hw⟩⟩
    obtain ⟨t,ht⟩ := (isCompact_sphere (0:W) 1).elim_finite_subcover O ho hcover
    have hlist (p : S) : ∃ u : Finset (Submodule ℂ A), ∀ b : B,
        LinearMap.ker (C.flip b) ≤ T p → LinearMap.ker (C.flip b) ∈ u := by
      let M := T p
      let D : M →ₗ[ℂ] B →ₗ[ℂ] E := C.comp M.subtype
      let Dp (v : M) (b : B) := Cp v b
      have gD : CrossGram (fun a b => D a b) Dp := fun a c b d => g a c b d
      have hlt : Module.finrank ℂ M < n := by
        have h := Submodule.finrank_lt_finrank_of_lt (hp p)
        simpa only [finrank_top,hn] using h
      obtain ⟨u,hu⟩ := ih _ hlt D Dp gD rfl
      refine ⟨u.image (Submodule.map M.subtype),fun b hM => ?_⟩
      refine Finset.mem_image.mpr ⟨LinearMap.ker (D.flip b), hu b,?_⟩
      ext a
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro ha
        exact ⟨⟨a,hM ha⟩,ha,rfl⟩
    choose u hu using hlist
    refine ⟨insert ⊤ (t.biUnion u),fun b => ?_⟩
    obtain ⟨v,w,hvw,_⟩ := Submodule.existsUnique_add_of_isCompl hW b
    have hv (a : A) : C a v = 0 := mem_zeroFiber.mp v.2 a Submodule.mem_top
    have hw (a : A) : C a b = C a w := by rw [← hvw,map_add,hv,zero_add]
    by_cases he : w = 0
    · have hk : LinearMap.ker (C.flip b) = ⊤ := by
        apply le_antisymm le_top
        intro a _
        change C a b = 0
        rw [hw,he]
        simp
      exact Finset.mem_insert.mpr (Or.inl hk)
    obtain ⟨r,hr,hunit⟩ := normalize_unit w he
    obtain ⟨p,hpU⟩ := Set.mem_iUnion.mp (ht hunit)
    obtain ⟨hpt,hpr⟩ := Set.mem_iUnion.mp hpU
    have hk : LinearMap.ker (C.flip b) = LinearMap.ker (C.flip ((r • w : W) : B)) := by
      ext a
      change C a b = 0 ↔ C a (r • (w:B)) = 0
      rw [hw,map_smul]
      exact ⟨fun h => by simp [h],fun h => (smul_eq_zero.mp h).resolve_left hr⟩
    have hM : LinearMap.ker (C.flip b) ≤ T p := hk.symm ▸ hok p (r • w) hpr
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p,hpt,hu p b hM⟩))

/-- Finite first-kernel images for arbitrary finite crossed Gram systems. -/
theorem crossed_gram_first_kernels_finite
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) :
    (Set.range (fun b : B => LinearMap.ker (C.flip b))).Finite := by
  obtain ⟨t,ht⟩ := finite_crossed_gram_first_kernels_of_dim
    (Module.finrank ℂ A) C Cp g rfl
  exact t.finite_toSet.subset (by rintro _ ⟨b,rfl⟩; exact ht b)

#print axioms finite_crossed_gram_first_kernels_of_dim
#print axioms crossed_gram_first_kernels_finite
end PPTRank
