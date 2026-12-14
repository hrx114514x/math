import Suite.RankV10CrossedGramSaturatedChart

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

/-- The literal multiplicity sum asserted for the original three by n
crossed-Gram map whose rank is n+1, with the actual finite affine chart. -/
theorem actual_old_crossed_gram_chart_has_exact_multiplicity
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (hA : Module.finrank ℂ A = 3)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (L : A →ₗ[ℂ] ℂ) (a₀ : A) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
      (t : Finset (Fin 2 → ℂ)),
      L a₀=1 ∧ (∀ a b, a ≠ 0 → b ≠ 0 → L a=0 → C a b ≠ 0) ∧
      (∀ x, x ∈ t ↔ ∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0) ∧
      (∑ x : t, (Module.finrank ℂ (LinearMap.ker (C (a₀+(d x.1 : A))))+1).choose 2) =
        (Module.finrank ℂ B+1).choose 2 := by
  obtain ⟨L,a₀,d,t,hL,hInf,hX⟩ := actual_old_zero_directions_have_finite_affine_chart C Cp g hA htwo
  refine ⟨L,a₀,d,t,hL,hInf,hX,?_⟩
  apply crossed_gram_affine_clean_configuration_conserves_nullities C Cp g hA (LinearMap.id :
    E →ₗ[ℂ] E) hE htwo L a₀ hL d t hInf (fun x hx => (hX x).mp hx) (fun x hx => (hX x).mpr hx)
  intro x hx y hy hxy
  rw [LinearMap.ker_id]
  exact disjoint_bot_left

/-- A chart with saturated old product zeros rules out a high
differential of the actual crossed-Gram family, by keeping the
same line at infinity in the extra-zero projection. -/
theorem actual_crossed_gram_differential_le_of_saturated_chart
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hn : 0 < Module.finrank ℂ B)
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (hL : L a₀ = 1)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) (t : Finset (Fin 2 → ℂ))
    (hInf : ∀ a b, a ≠ 0 → b ≠ 0 → L a=0 → C a b ≠ 0)
    (hOld : ∀ x ∈ t, ∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0)
    (hSum : (∑ x : t, (Module.finrank ℂ (LinearMap.ker (C (a₀+(d x.1 : A))))+1).choose 2) =
      (Module.finrank ℂ B+1).choose 2) (p : A × B) :
    Module.finrank ℂ (LinearMap.range (productBilinearDifferential C p.1 p.2)) ≤
      Module.finrank ℂ B+1 := by
  classical
  by_contra hn'
  have h2 : Module.finrank ℂ (LinearMap.ker L) = 2 := by
    rw [← d.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hr : Module.finrank ℂ B+2 ≤ Module.finrank ℂ (LinearMap.range (productBilinearDifferential C p.1 p.2)) :=
    by omega
  obtain ⟨Q,w,hw,hQw,_,hKeep,hLine⟩ := high_derivative_forces_extra_zero_preserving_projective_line
    (A := A) (B := B) (E := E) (E' := E') C Cp g hA htwo L h2 hInf p hr
  have hF : Module.finrank ℂ (Fin (Module.finrank ℂ B+1) → ℂ) = Module.finrank ℂ B+1 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hw1 : w.1 ≠ 0 := by intro H; exact hw (by rw [H,map_zero,LinearMap.zero_apply])
  have hw2 : w.2 ≠ 0 := by intro H; exact hw (by rw [H,map_zero])
  have hLn : L w.1 ≠ 0 := fun H => hLine w.1 w.2 hw1 hw2 H hQw
  have hNorm : L ((L w.1)⁻¹ • w.1) = 1 := by simp [hLn]
  let a := (L w.1)⁻¹ • w.1
  let z : LinearMap.ker L := ⟨a-a₀,by change L (a-a₀) = 0; rw [map_sub,hNorm,hL,sub_self]⟩
  let x := d.symm z
  have hx : a₀+(d x : A) = a := by
    change a₀ + (d (d.symm z) : A) = a
    rw [LinearEquiv.apply_symm_apply]
    change a₀+(a-a₀)=a
    abel
  have ha0 (x : Fin 2 → ℂ) : a₀+(d x : A) ≠ 0 := by
    intro H
    have he := congrArg (fun b : A => L b) H
    change L (a₀+(d x : A)) = L 0 at he
    rw [map_add,hL,show L (d x : A) = 0 from (d x).2,add_zero,map_zero] at he
    exact one_ne_zero he
  have hKeep' (x : Fin 2 → ℂ) (y : B) (hy : y ≠ 0) (hxy : C (a₀+(d x : A)) y = 0) :=
    hKeep _ _ (ha0 x) hy hxy
  have hExtra : Q (C (a₀+(d x : A)) w.2) = 0 := by
    rw [hx]
    change Q (C ((L w.1)⁻¹ • w.1) w.2) = 0
    rw [map_smul,LinearMap.smul_apply,map_smul,hQw,smul_zero]
  have hm := projected_saturated_chart_excludes_extra_zero C Q hF hn L a₀ d t hLine hOld
    (fun x _ => hKeep' x) hSum x ⟨w.2,hw2,hExtra⟩
  obtain ⟨y,hy,hy0⟩ := hOld x hm
  have he := projected_slice_retains_old_kernel C Q (a₀+(d x : A)) y hy0 (hKeep' x y hy hy0)
  have hW : w.2 ∈ LinearMap.ker (Q.comp (C (a₀+(d x : A)))) := hExtra
  rw [he] at hW
  have h0 := LinearMap.mem_ker.mp hW
  rw [hx] at h0
  change C ((L w.1)⁻¹ • w.1) w.2 = 0 at h0
  rw [map_smul,LinearMap.smul_apply] at h0
  exact hw ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hLn))

#print axioms actual_old_crossed_gram_chart_has_exact_multiplicity
#print axioms actual_crossed_gram_differential_le_of_saturated_chart
end PPTRank
