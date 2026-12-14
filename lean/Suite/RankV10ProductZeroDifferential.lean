import Suite.RankV10ThreeDimensionalFibers

open scoped InnerProductSpace
namespace PPTRank

variable {A B E E' : Type*}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- The homogeneous derivative at a product zero of a bilinear map. -/
def productBilinearDifferential (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (x : A) (y : B) :
    A × B →ₗ[ℂ] E :=
  (C.flip y).comp (LinearMap.fst ℂ A B) + (C x).comp (LinearMap.snd ℂ A B)

/-- At an actual PPT product zero the derivative is a direct orthogonal
sum from the two factors. This gives the exact normal-space injectivity
statement used before invoking the geometric excess-intersection formula. -/
theorem crossed_gram_product_zero_differential
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (x : A) (y : B) (hz : C x y = 0) :
    LinearMap.ker (productBilinearDifferential C x y) =
      (LinearMap.ker (C.flip y)).prod (LinearMap.ker (C x)) ∧
    Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) =
      Module.finrank ℂ (LinearMap.range (C.flip y)) + Module.finrank ℂ (LinearMap.range (C x)) := by
  have hdis : Disjoint (LinearMap.range (C.flip y)) (LinearMap.range (C x)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    have hh := (orthog_of_product_zero g hz u v).1
    exact (@inner_self_eq_zero ℂ _ _ _ _).mp (by simpa only [hv] using hh)
  have hker : LinearMap.ker (productBilinearDifferential C x y) =
      (LinearMap.ker (C.flip y)).prod (LinearMap.ker (C x)) := by
    ext p
    change C p.1 y + C x p.2 = 0 ↔ C p.1 y = 0 ∧ C x p.2 = 0
    constructor
    · intro h
      have he : C p.1 y = -C x p.2 := eq_neg_of_add_eq_zero_left h
      have hL : C p.1 y ∈ LinearMap.range (C.flip y) := ⟨p.1,rfl⟩
      have hR : C p.1 y ∈ LinearMap.range (C x) :=
        he ▸ (LinearMap.range (C x)).neg_mem (show C x p.2 ∈ LinearMap.range (C x) from ⟨p.2,rfl⟩)
      have hs := Submodule.disjoint_def.mp hdis _ hL hR
      exact ⟨hs,by simpa only [hs,zero_add] using h⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂,add_zero]
  have hr : LinearMap.range (productBilinearDifferential C x y) =
      LinearMap.range (C.flip y) ⊔ LinearMap.range (C x) := by
    ext z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨C p.1 y,⟨p.1,rfl⟩,C x p.2,⟨p.2,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
      exact ⟨(a,b),rfl⟩
  refine ⟨hker,?_⟩
  rw [hr]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (C.flip y)) (LinearMap.range (C x))
  rwa [hdis.eq_bot,finrank_bot,add_zero] at hd

/-- Exact transverse derivative rank for the three-dimensional first
support in the source: 2 plus the rank of the old second slice. -/
theorem three_dimensional_product_zero_differential_rank
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hz : C x y = 0) :
    Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) =
      2 + (Module.finrank ℂ B - Module.finrank ℂ (LinearMap.ker (C x))) := by
  have k := (C.flip y).finrank_range_add_finrank_ker
  have h := htwo y hy
  have hL : Submodule.span ℂ {x} ≤ LinearMap.ker (C.flip y) := by
    apply Submodule.span_le.mpr
    rintro a (rfl : a = x)
    exact hz
  have hh := Submodule.finrank_mono hL
  rw [finrank_span_singleton hx] at hh
  have hyD := (C x).finrank_range_add_finrank_ker
  rw [(crossed_gram_product_zero_differential C Cp g x y hz).2]
  omega

#print axioms crossed_gram_product_zero_differential
#print axioms three_dimensional_product_zero_differential_rank
end PPTRank
