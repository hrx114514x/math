import Suite.RankV10ProductZeroDifferential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2500000

/-- A uniformly small bilinear error cannot cancel an injective linear
leading term. The estimate is uniform in the normal direction itself. -/
theorem injective_linear_part_resists_small_bilinear_error
    {U V W F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (L : U × V →ₗ[ℂ] F) (hL : Function.Injective L)
    (B : U →ₗ[ℂ] W →ₗ[ℂ] F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : U × V) (w : W), ‖w‖ < ε → L p + B p.1 w = 0 → p = 0 := by
  obtain ⟨F0,hF⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let Fc := LinearMap.toContinuousLinearMap F0
  let Bc : U →L[ℂ] W →L[ℂ] F :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  let K := ‖Fc‖ * ‖Bc‖
  have hK : 0 ≤ K := mul_nonneg Fc.opNorm_nonneg Bc.opNorm_nonneg
  refine ⟨(K+1)⁻¹,inv_pos.mpr (by linarith),fun p w hw he => ?_⟩
  apply Classical.byContradiction
  intro hp
  have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hPL : Fc (L p) = p := DFunLike.congr_fun hF p
  have hLB : L p = - B p.1 w := eq_neg_of_add_eq_zero_left he
  have hB : ‖B p.1 w‖ ≤ ‖Bc‖ * ‖p‖ * ‖w‖ := by
    calc
      _ ≤ ‖Bc p.1‖ * ‖w‖ := (Bc p.1).le_opNorm w
      _ ≤ (‖Bc‖ * ‖p.1‖) * ‖w‖ := mul_le_mul_of_nonneg_right (Bc.le_opNorm _) (norm_nonneg _)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_fst_le p) Bc.opNorm_nonneg) (norm_nonneg _)
  have hbnd : ‖p‖ ≤ ‖p‖ * (K * ‖w‖) := by
    calc
      _ = ‖Fc (L p)‖ := by rw [hPL]
      _ ≤ ‖Fc‖ * ‖L p‖ := Fc.le_opNorm _
      _ = ‖Fc‖ * ‖B p.1 w‖ := by rw [hLB,norm_neg]
      _ ≤ ‖Fc‖ * (‖Bc‖ * ‖p‖ * ‖w‖) := mul_le_mul_of_nonneg_left hB Fc.opNorm_nonneg
      _ = _ := by dsimp [K]; ring
  have hlt : K * ‖w‖ < 1 := by
    have he : 0 < K+1 := by linarith
    have hm := (lt_div_iff₀ he).mp (show ‖w‖ < 1/(K+1) by simpa only [one_div] using hw)
    nlinarith [norm_nonneg w]
  exact (not_lt_of_ge hbnd) (by simpa using mul_lt_mul_of_pos_left hlt hnorm)

/-- An actual projected clean component has exactly the same local zero
set as the old component in an affine first-direction chart. This is
the local set statement, not a statement about the sum of global
intersection multiplicities. -/
theorem old_clean_projected_component_local_zero_set
    {A B E E' F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (x : A) (y : B) (hz : C x y = 0)
    (Q : E →ₗ[ℂ] F)
    (hKeep : Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C x y)))
    (A₁ : Submodule ℂ A) (hA : IsCompl (LinearMap.ker (C.flip y)) A₁)
    (B₁ : Submodule ℂ B) (hB : IsCompl (LinearMap.ker (C x)) B₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A₁) (b : B), ‖b-y‖ < ε →
      (Q (C (x+(a:A)) b) = 0 ↔ a = 0 ∧ C x b = 0) := by
  let D := productBilinearDifferential C x y
  let M : A₁ × B₁ →ₗ[ℂ] A × B :=
    (A₁.subtype.comp (LinearMap.fst ℂ A₁ B₁)).prod (B₁.subtype.comp (LinearMap.snd ℂ A₁ B₁))
  let L := Q.comp (D.comp M)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ h
    have hD : D ((a:A),(b:B)) = 0 :=
      Submodule.disjoint_def.mp hKeep _ (LinearMap.mem_ker.mpr h) ⟨((a:A),(b:B)),rfl⟩
    have hd : ((a:A),(b:B)) ∈ LinearMap.ker D := hD
    change ((a:A),(b:B)) ∈ LinearMap.ker (productBilinearDifferential C x y) at hd
    rw [(crossed_gram_product_zero_differential C Cp g x y hz).1] at hd
    exact Prod.ext (Subtype.ext (Submodule.disjoint_def.mp hA.disjoint _ hd.1 a.2))
      (Subtype.ext (Submodule.disjoint_def.mp hB.disjoint _ hd.2 b.2))
  let Cerr : A₁ →ₗ[ℂ] B →ₗ[ℂ] F := Q.compRight.comp (C.comp A₁.subtype)
  obtain ⟨ε,hε,hbnd⟩ := injective_linear_part_resists_small_bilinear_error L hL Cerr
  refine ⟨ε,hε,fun a b hb => ?_⟩
  constructor
  · intro he
    obtain ⟨v,w,hd,_⟩ := Submodule.existsUnique_add_of_isCompl hB (b-y)
    have hc : C x (v:B) = 0 := LinearMap.mem_ker.mp v.2
    have hb' : C x b = C x (w:B) := by
      have h := congrArg (C x) hd
      rw [map_add,map_sub,hz,hc,zero_add,sub_zero] at h
      exact h.symm
    have h0 : L (a,w) + Cerr a (b-y) = 0 := by
      change Q (C a y + C x (w:B)) + Q (C a (b-y)) = 0
      rw [← hb',← map_add,map_sub]
      rw [show C a y + C x b + (C a b - C a y) = C x b + C a b by abel]
      simpa only [map_add,LinearMap.add_apply] using he
    have hP := hbnd (a,w) (b-y) hb h0
    have he' : a = 0 := congrArg Prod.fst hP
    have hw' : w = 0 := congrArg Prod.snd hP
    exact ⟨he',by rw [hb',hw']; simp⟩
  · rintro ⟨ha,hh⟩
    simp [ha,hh]

#print axioms injective_linear_part_resists_small_bilinear_error
#print axioms old_clean_projected_component_local_zero_set
end PPTRank
