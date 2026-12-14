import Suite.RankV10OriginalThreeDTerminal
namespace PPTRank
set_option maxHeartbeats 500000

/-- Passing to the effective first support and pulling back a genuine
compression preserves its exact codimension, with no injectivity
assumption on the quotient map. -/
theorem actual_retained_core_pullback_exact_first_codimension
    {K A B : Type*} [DivisionRing K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (f : A→ₗ[K] B) (hf : Function.Surjective f) (V : Submodule K B) :
    Module.finrank K (V.comap f)+Module.finrank K B=
      Module.finrank K A+Module.finrank K V := by
  let P := V.comap f
  let F : P→ₗ[K] V := (f.comp P.subtype).codRestrict V (fun a => a.2)
  have hF : Function.Surjective F := by
    intro v
    obtain ⟨a,ha⟩ := hf v.1
    exact ⟨⟨a, by change f a∈V; rw [ha]; exact v.2⟩,Subtype.ext ha⟩
  have hsub : LinearMap.ker f≤P := by
    intro a ha
    change f a∈V
    rw [LinearMap.mem_ker.mp ha]
    exact V.zero_mem
  have hKer : LinearMap.ker F=(LinearMap.ker f).comap P.subtype := by
    ext a
    constructor
    · intro h
      exact congrArg Subtype.val (LinearMap.mem_ker.mp h)
    · intro h
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp h))
  have hK : Module.finrank K (LinearMap.ker F)=Module.finrank K (LinearMap.ker f) := by
    rw [hKer]
    exact (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq
  have hDim := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr hF,finrank_top,hK] at hDim
  have hDim' := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at hDim'
  change Module.finrank K P+Module.finrank K B=Module.finrank K A+Module.finrank K V
  omega

/-- Quotienting only the invisible first directions of the retained
core preserves the actual compressed Gram image and common zero fiber,
and hence the exact surplus on every pullback restriction. -/
theorem actual_core_effective_first_pullbacks_preserve_surplus
    {A B E T : Type*}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (D : T→ₗ[ℂ] B→ₗ[ℂ] E)
    (f : A→ₗ[ℂ] T) (hf : Function.Surjective f)
    (h : ∀ a b,C a b=D (f a) b) (V : Submodule ℂ T) :
    surplus C (V.comap f)=surplus D V := by
  have hZ : zeroFiber C (V.comap f)=zeroFiber D V := by
    ext b
    rw [mem_zeroFiber,mem_zeroFiber]
    constructor
    · intro H t ht
      obtain ⟨a,ha⟩ := hf t
      have haV : f a∈V := by rw [ha]; exact ht
      rw [←ha,←h]
      exact H a haV
    · intro H a ha
      rw [h]
      exact H (f a) ha
  have hG : gramSpan C (V.comap f) ⊤=gramSpan D V ⊤ := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro z ⟨a,ha,b,hb,rfl⟩
      rw [h]
      exact Submodule.subset_span ⟨f a,ha,b,hb,rfl⟩
    · rintro z ⟨t,ht,b,hb,rfl⟩
      obtain ⟨a,ha⟩ := hf t
      exact Submodule.subset_span ⟨a,(show f a∈V by rw [ha]; exact ht),b,hb,by rw [h,ha]⟩
  unfold surplus localRankB
  rw [hZ,hG]

/-- The source stop-two budget, once the actual retained-core restriction
with surplus one has been produced.  Pull back the two-dimensional loss,
then apply the source's surplus-one stopping estimate. -/
theorem sharp_stop_two_of_retained_core_two_direction_descent
    {A B E T B' E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup B'] [Module ℂ B'] [FiniteDimensional ℂ B']
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (D : T→ₗ[ℂ] B'→ₗ[ℂ] E')
    (U : Submodule ℂ A) (f : U→ₗ[ℂ] T) (hf : Function.Surjective f) (d : ℕ)
    (stop : ∀ W : Submodule ℂ A,surplus C W=1→Module.finrank ℂ W≤d)
    (preserve : ∀ V : Submodule ℂ T,surplus C ((V.comap f).map U.subtype)=surplus D V)
    (V : Submodule ℂ T) (hV : Module.finrank ℂ V+2=Module.finrank ℂ T)
    (hSurp : surplus D V=1) :
    Module.finrank ℂ U≤d+2 := by
  have H := actual_retained_core_pullback_exact_first_codimension f hf V
  have hr : Module.finrank ℂ ((V.comap f).map U.subtype)=Module.finrank ℂ (V.comap f) :=
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective (V.comap f)).finrank_eq.symm
  have hs := stop ((V.comap f).map U.subtype) ((preserve V).trans hSurp)
  omega

#print axioms actual_retained_core_pullback_exact_first_codimension
#print axioms actual_core_effective_first_pullbacks_preserve_surplus
#print axioms sharp_stop_two_of_retained_core_two_direction_descent
end PPTRank
