import Suite.RankV10ProjectedDifferential
import Suite.RankV10SquarePencilObstruction
import Suite.RankCompression

open scoped InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 2500000

/-- Exact algebraic birank upper bound after the geometric differential-rank
input. The basis's first vector is injective and every affine parameterization
of a pencil through it has at most one exceptional parameter. These are
explicit hypotheses; no conclusion from clean zeros to the global affine
differential rank is assumed within the proof. -/
theorem three_by_n_target_le_of_global_differential_bound
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis (Fin 3) ℂ A)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullE : gramSpan C ⊤ ⊤ = ⊤)
    (hx : Function.Injective (C (e 0)))
    (onlyOne : ∀ u : A, (∀ r : ℂ, u ≠ r • e 0) →
      ∀ (r s : ℂ) (b c : B), b ≠ 0 → c ≠ 0 →
        C (u-r • e 0) b = 0 → C (u-s • e 0) c = 0 → r = s)
    (hD : ∀ y, Module.finrank ℂ (LinearMap.range (productBilinearDifferential C (e 0) y)) ≤
      Module.finrank ℂ B + 1) :
    Module.finrank ℂ E ≤ Module.finrank ℂ B + 1 := by
  classical
  let R := LinearMap.range (C (e 0))
  let S := R.mkQ.comp (C (e 1))
  let T := R.mkQ.comp (C (e 2))
  have hq := projected_slices_pointwise_dependent_of_differential_bound C (e 0) (e 1) (e 2) hx hD
  have hR : Module.finrank ℂ R = Module.finrank ℂ B :=
    (LinearEquiv.ofInjective (C (e 0)) hx).finrank_eq.symm
  have h0 (b : B) : R.mkQ (C (e 0) b) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr ⟨b,rfl⟩
  have hImpossible (i j : Fin 3) (hi0 : i ≠ 0) (hij : i ≠ j) (d : ℂ)
      (hd : R.mkQ.comp (C (e i)) = d • (R.mkQ.comp (C (e j)))) : False := by
    let u := e i - d • e j
    have hu (r : ℂ) : u ≠ r • e 0 := by
      intro hh
      have h := congrArg (fun a => e.repr a i) hh
      simp [u,map_sub,map_smul,hi0,hij,Ne.symm hi0,Ne.symm hij] at h
    apply shared_target_pencil_cannot_have_single_exception C Cp g fullA (e 0) u hu hx (onlyOne u hu)
    rintro _ ⟨b,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero R).mp
    have hv := DFunLike.congr_fun hd b
    change R.mkQ (C (e i) b) = d • R.mkQ (C (e j) b) at hv
    change R.mkQ (C (e i-d • e j) b) = 0
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,map_sub,map_smul,hv,sub_self]
  rcases projected_pencil_dichotomy S T hq with ⟨d,hd⟩ | ⟨d,hd⟩ | ⟨z,hS,hT⟩
  · exact False.elim (hImpossible 2 1 (by decide) (by decide) d hd)
  · exact False.elim (hImpossible 1 2 (by decide) (by decide) d hd)
  let W := Submodule.span ℂ {z}
  have hg (a : A) (b : B) : R.mkQ (C a b) ∈ W := by
    have hval : a = ∑ i : Fin 3, e.repr a i • e i := (e.sum_repr a).symm
    have hsum : R.mkQ (C a b) = ∑ i : Fin 3, e.repr a i • R.mkQ (C (e i) b) := by
      calc
        _ = R.mkQ (C (∑ i : Fin 3, e.repr a i • e i) b) :=
          congrArg (fun v => R.mkQ (C v b)) hval
        _ = _ := by simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
    rw [hsum]
    apply W.sum_mem
    intro i _
    apply W.smul_mem
    fin_cases i
    · change R.mkQ (C (e 0) b) ∈ W
      rw [h0]
      exact W.zero_mem
    · exact hS ⟨b,rfl⟩
    · exact hT ⟨b,rfl⟩
  have hs : gramSpan C ⊤ ⊤ ≤ W.comap R.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,_,rfl⟩
    exact hg a b
  rw [fullE] at hs
  have hW : W = ⊤ := by
    apply le_antisymm le_top
    intro q _
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective R q
    exact hs Submodule.mem_top
  have hQ : Module.finrank ℂ (E ⧸ R) ≤ 1 := by
    by_cases hz : z = 0
    · have he : W = ⊥ := by simp [W,hz]
      have hd : Module.finrank ℂ (⊤ : Submodule ℂ (E ⧸ R)) = 0 := by
        rw [← hW,he,finrank_bot]
      rw [finrank_top] at hd
      omega
    · have hd : Module.finrank ℂ W = 1 := finrank_span_singleton hz
      rw [hW,finrank_top] at hd
      omega
  have hf := Submodule.finrank_quotient_add_finrank R
  omega

#print axioms three_by_n_target_le_of_global_differential_bound
end PPTRank
