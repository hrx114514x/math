import Suite.RankV10ArbitraryActualDescent
namespace PPTRank
set_option maxHeartbeats 1500000

/-- A bijective change of actual second coordinates preserves every
first-compression surplus. -/
theorem actual_surplus_unchanged_under_second_linear_equiv
    {A B T E : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (D : A→ₗ[ℂ] T→ₗ[ℂ] E) (f : T≃ₗ[ℂ] B)
    (h : ∀ a t,C a (f t)=D a t) (U : Submodule ℂ A) :
    surplus C U=surplus D U := by
  have hZ : (zeroFiber D U).map f.toLinearMap=zeroFiber C U := by
    ext b
    constructor
    · rintro ⟨t,ht,rfl⟩
      apply mem_zeroFiber.mpr
      intro a ha
      change C a (f t)=0
      rw [h]
      exact mem_zeroFiber.mp ht a ha
    · intro hb
      refine ⟨f.symm b,mem_zeroFiber.mpr ?_,f.apply_symm_apply b⟩
      intro a ha
      rw [←h,f.apply_symm_apply]
      exact mem_zeroFiber.mp hb a ha
  have hG : gramSpan C U ⊤=gramSpan D U ⊤ := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro z ⟨a,ha,b,_,rfl⟩
      refine Submodule.subset_span ⟨a,ha,f.symm b,Submodule.mem_top,?_⟩
      rw [←h,f.apply_symm_apply]
    · rintro z ⟨a,ha,t,_,rfl⟩
      exact Submodule.subset_span ⟨a,ha,f t,Submodule.mem_top,h a t⟩
  have hZdim := (Submodule.equivMapOfInjective f.toLinearMap f.injective (zeroFiber D U)).finrank_eq
  rw [hZ] at hZdim
  have HF := f.finrank_eq
  unfold surplus localRankB
  rw [hG,←hZdim,←HF]

/-- Recursively peel every actual rank-zero or rank-one second slice
as a genuine submodule of the original second factor, preserving
surplus for every possible later first restriction. -/
theorem actual_second_peeling_has_retained_submodule
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) :
    ∃ (R : Submodule ℂ B),
      let D := (LinearMap.domRestrict' R).comp C
      (∀ U : Submodule ℂ A,surplus D U=surplus C U) ∧
      (∀ b : R,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b))) := by
  suffices H : ∀ n (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (D : A →ₗ[ℂ] Y →ₗ[ℂ] E) (Dp : A → Y → E'),
      CrossGram (fun a b => D a b) Dp → Module.finrank ℂ Y=n →
      ∃ R : Submodule ℂ Y,
        let F := (LinearMap.domRestrict' R).comp D
        (∀ U : Submodule ℂ A,surplus F U=surplus D U) ∧
        (∀ b : R,b≠0→2≤Module.finrank ℂ (LinearMap.range (F.flip b))) from
    H _ B C Cp g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ _ D Dp gD hDim
    by_cases ht : ∀ b : Y, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (D.flip b))
    · let F := (LinearMap.domRestrict' (⊤ : Submodule ℂ Y)).comp D
      let e : (⊤ : Submodule ℂ Y)≃ₗ[ℂ] Y := Submodule.topEquiv
      refine ⟨⊤,fun U => (actual_surplus_unchanged_under_second_linear_equiv D F e (fun _ _ => rfl) U).symm,?_⟩
      intro b hb
      have hy : (b:Y)≠0 := fun H => hb (Subtype.ext H)
      change 2≤Module.finrank ℂ (LinearMap.range (D.flip (b:Y)))
      exact ht b hy
    push_neg at ht
    obtain ⟨b,hb,hr⟩ := ht
    have split : ∃ R : Submodule ℂ Y, Module.finrank ℂ R+1=Module.finrank ℂ Y ∧
        ∀ U : Submodule ℂ A, surplus ((LinearMap.domRestrict' R).comp D) U=surplus D U := by
      by_cases h0 : Module.finrank ℂ (LinearMap.range (D.flip b))=0
      · have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
        exact rank_zero_second_split_preserves_surplus_on_all_first_restrictions D b hb
          (fun a => DFunLike.congr_fun hz a)
      · have h1 : Module.finrank ℂ (LinearMap.range (D.flip b))=1 := by omega
        exact rank_one_second_split_preserves_surplus_on_all_first_restrictions D Dp gD b h1
    obtain ⟨R,hR,heq⟩ := split
    let F := (LinearMap.domRestrict' R).comp D
    have gF : CrossGram (fun a b => F a b) (fun a b => Dp a b) := fun a x b y => gD a x b y
    obtain ⟨Q,hQ,hTwo⟩ := ih (Module.finrank ℂ R) (by omega) R F (fun a b => Dp a b) gF rfl
    let K := Q.map R.subtype
    let e : Q≃ₗ[ℂ] K := Submodule.equivMapOfInjective R.subtype R.subtype_injective Q
    let G := (LinearMap.domRestrict' K).comp D
    let W := (LinearMap.domRestrict' Q).comp F
    have hG (a : A) (q : Q) : G a (e q)=W a q := rfl
    refine ⟨K,fun U => (actual_surplus_unchanged_under_second_linear_equiv G W e hG U).trans
      ((hQ U).trans (heq U)),?_⟩
    intro k hk
    obtain ⟨q,rfl⟩ := e.surjective k
    have H := hTwo q (fun H => hk (by rw [H,map_zero]))
    have hg : G.flip (e q)=W.flip q := by ext x; exact hG x q
    rwa [hg]

#print axioms actual_second_peeling_has_retained_submodule
end PPTRank
