import Suite.RankStep
import Suite.RankV10NumericalProductFreeSlices
import Suite.RankMaximalSlice
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualAffinePencilZeroLocus
import Suite.RankV10PencilExactConservation
import Suite.RankV10ProductFreePencilDimension
import Mathlib.Analysis.InnerProductSpace.Projection

namespace PPTRank
open scoped InnerProductSpace Matrix

/-- The product-free Segre dimension lower bound when the first
factor has dimension at most two. Uses an actual injective pencil,
not an assumed projective dimension estimate. -/
theorem product_free_bilinear_target_dimension_of_small_first
    {X Y G : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
    (D : X →ₗ[ℂ] Y →ₗ[ℂ] G)
    (hX : 0 < Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hSmall : Module.finrank ℂ X ≤ 2)
    (hfree : ∀ x : X, x ≠ 0 → ∀ y : Y, y ≠ 0 → D x y ≠ 0) :
    Module.finrank ℂ X + Module.finrank ℂ Y - 1 ≤ Module.finrank ℂ G := by
  classical
  letI : Nontrivial Y := Module.finrank_pos_iff.mp hY
  let e := Module.finBasis ℂ X
  let i₀ : Fin (Module.finrank ℂ X) := ⟨0,hX⟩
  let S := D (e i₀)
  have hS : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun y hy => by
    by_contra! hy0
    exact hfree (e i₀) (e.ne_zero i₀) y hy0 hy
  by_cases hOne : Module.finrank ℂ X = 1
  · have hd := (LinearMap.finrank_range_of_inj hS).symm.trans_le
      (Submodule.finrank_le (LinearMap.range S))
    omega
  · let i₁ : Fin (Module.finrank ℂ X) := ⟨1,by omega⟩
    have h01 : i₀ ≠ i₁ := fun H => by
      have H' := congrArg Fin.val H
      change (0:ℕ)=1 at H'
      omega
    let T := D (e i₁)
    have hp (r : ℂ) : e i₁-r • e i₀ ≠ 0 := by
      intro H
      have H' := congrArg (fun x => e.repr x i₁) H
      simp [Basis.repr_self,Finsupp.single_apply,h01, map_sub,map_smul] at H'
    have hP (r : ℂ) : Function.Injective (T-r • S) :=
      (injective_iff_map_eq_zero _).mpr fun y hy => by
        by_contra! hy0
        apply hfree _ (hp r) y hy0
        simpa only [map_sub D,map_smul D,LinearMap.sub_apply,LinearMap.smul_apply] using hy
    have hdim := product_free_two_slice_target_dimension S T hS hP
    omega

/-- Actual rank lower bound on a product-free rectangle with one
small factor. The target is the literal span of its Gram columns. -/
theorem product_free_rectangle_gram_dimension_of_small_factor
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (X : Submodule ℂ A) (Y : Submodule ℂ B)
    (hX : 0 < Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hSmall : Module.finrank ℂ X ≤ 2 ∨ Module.finrank ℂ Y ≤ 2)
    (hfree : ∀ a ∈ X, a ≠ 0 → ∀ b ∈ Y, b ≠ 0 → C a b ≠ 0) :
    Module.finrank ℂ X+Module.finrank ℂ Y-1 ≤ Module.finrank ℂ (gramSpan C X Y) := by
  let S := gramSpan C X Y
  let D : X →ₗ[ℂ] Y →ₗ[ℂ] S :=
    { toFun := fun x => ((C x).domRestrict Y).codRestrict S fun y =>
        Submodule.subset_span ⟨x,x.2,y,y.2,rfl⟩
      map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp)
      map_smul' := fun r x => LinearMap.ext fun z => Subtype.ext (by simp) }
  have hD (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0) : D x y ≠ 0 := by
    intro h
    exact hfree x x.2 (fun hn => hx (Subtype.ext hn)) y y.2 (fun hn => hy (Subtype.ext hn))
      (congrArg Subtype.val h)
  rcases hSmall with h | h
  · exact product_free_bilinear_target_dimension_of_small_first D hX hY h hD
  · have H := product_free_bilinear_target_dimension_of_small_first D.flip hY hX h
      (fun y hy x hx => hD x hx y hy)
    simpa only [add_comm (Module.finrank ℂ Y)] using H

#print axioms product_free_bilinear_target_dimension_of_small_first
#print axioms product_free_rectangle_gram_dimension_of_small_factor

/-- In the true crossed Gram projection used by the source, every
column over the common second kernel has zero old projection on
both the unprimed and the partial-transposed sides. -/
theorem common_second_kernel_has_zero_old_orthogonal_projections
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (a : A) (v : B) (hv : v ∈ zeroFiber C U) :
    (gramSpan C U ⊤).orthogonalProjection (C a v) = 0 ∧
    (Submodule.span ℂ {z | ∃ u ∈ U, ∃ b, Cp u b=z}).orthogonalProjection (Cp a v) = 0 := by
  constructor
  · apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro z ⟨u,hu,b,_,rfl⟩
      exact (orthog_of_product_zero g (mem_zeroFiber.mp hv u hu) a b).1
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_left,hx,hy]
    · intro c x _ hx
      simp [inner_smul_left,hx]
  · apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro z ⟨u,hu,b,rfl⟩
      exact (orthog_of_product_zero g (mem_zeroFiber.mp hv u hu) a b).2
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_left,hx,hy]
    · intro c x _ hx
      simp [inner_smul_left,hx]

/-- Literal selected maximal first zero-fiber, together with an
arbitrary complementary first space. Its construction uses finite
rank only and does not posit the maximal subspace. -/
theorem choose_maximal_actual_first_zero_fiber
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (hz : ∃ a : A, ∃ b : B, a ≠ 0 ∧ b ≠ 0 ∧ C a b = 0)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (b₀ : B) (U H : Submodule ℂ A),
      b₀ ≠ 0 ∧ U = LinearMap.ker (C.flip b₀) ∧ IsCompl U H ∧
      0 < Module.finrank ℂ U ∧ 2 ≤ Module.finrank ℂ H ∧
      0 < Module.finrank ℂ (zeroFiber C U) ∧
      (∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U) := by
  classical
  let p (k : ℕ) := ∃ b : B, b ≠ 0 ∧ Module.finrank ℂ (LinearMap.ker (C.flip b)) = k
  obtain ⟨a,b,ha,hb,hab⟩ := hz
  have hp : p (Nat.findGreatest p (Module.finrank ℂ A)) :=
    Nat.findGreatest_spec (P := p) (Submodule.finrank_le (LinearMap.ker (C.flip b))) ⟨b,hb,rfl⟩
  obtain ⟨b₀,hb₀,hr⟩ := hp
  let U := LinearMap.ker (C.flip b₀)
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl U
  have hm (z : B) (hz : z ≠ 0) :
      Module.finrank ℂ (LinearMap.ker (C.flip z)) ≤ Module.finrank ℂ U := by
    change Module.finrank ℂ (LinearMap.ker (C.flip z)) ≤ Module.finrank ℂ (LinearMap.ker (C.flip b₀))
    rw [hr]
    exact Nat.le_findGreatest (P := p) (Submodule.finrank_le (LinearMap.ker (C.flip z))) ⟨z,hz,rfl⟩
  have h0 : 0 < Module.finrank ℂ (LinearMap.ker (C.flip b)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨a,hab⟩, fun h => ha (congrArg Subtype.val h)⟩
  have hR := (C.flip b₀).finrank_range_add_finrank_ker
  have hC := Submodule.finrank_add_eq_of_isCompl hH
  have hHor : 2 ≤ Module.finrank ℂ H := by
    have ht := htwo b₀ hb₀
    change Module.finrank ℂ (LinearMap.ker (C.flip b₀)) + Module.finrank ℂ H =
      Module.finrank ℂ A at hC
    omega
  have hbV : b₀ ∈ zeroFiber C U := mem_zeroFiber.mpr fun a ha => ha
  have hV : 0 < Module.finrank ℂ (zeroFiber C U) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b₀,hbV⟩,fun h => hb₀ (congrArg Subtype.val h)⟩
  exact ⟨b₀,U,H,hb₀,rfl,hH,h0.trans_le (hm b hb),hHor,hV,hm⟩

#print axioms common_second_kernel_has_zero_old_orthogonal_projections
#print axioms choose_maximal_actual_first_zero_fiber

/-- Exact source compression step without assuming a Segre bound,
whenever the maximal rectangle has a one- or two-dimensional factor.
The orthogonality/rank accounting uses the actual crossed Gram maps. -/
theorem maximal_actual_rectangle_small_factor_compression_step
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (d : ℕ)
    (hd : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U H : Submodule ℂ A) (hUH : IsCompl U H)
    (hp : 2 ≤ Module.finrank ℂ H) (hV : 0 < Module.finrank ℂ (zeroFiber C U))
    (hmax : ∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U)
    (hSmall : Module.finrank ℂ H ≤ 2 ∨ Module.finrank ℂ (zeroFiber C U) ≤ 2) :
    surplus C U + Module.finrank ℂ H ≤ d+1 ∧
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C U) := by
  have hFree (a : A) (ha : a ∈ H) (ha0 : a ≠ 0)
      (b : B) (hb : b ∈ zeroFiber C U) (hb0 : b ≠ 0) : C a b ≠ 0 :=
    maximal_fiber_no_product_zero C U H hUH.disjoint hmax ha ha0 hb hb0
  have hr := product_free_rectangle_gram_dimension_of_small_factor C H (zeroFiber C U)
    (by omega) hV hSmall hFree
  have budget := rectangle_rank_budget g (compressed_local_rank_bound_from_crossgram C Cp g) U H d hd hr
  have hCompl := Submodule.finrank_add_eq_of_isCompl hUH
  refine ⟨budget,?_⟩
  unfold CompressionStep
  omega

#print axioms maximal_actual_rectangle_small_factor_compression_step

open MvPolynomial

/-- Exact Segre lower bound with a three-dimensional first factor.
The literal affine determinant has positive length although a
product-free pencil would have no projective or affine rank drop. -/
theorem product_free_bilinear_target_dimension_three_first
    {X Y F : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (D : X →ₗ[ℂ] Y →ₗ[ℂ] F) (hX : Module.finrank ℂ X=3)
    (hY : 0 < Module.finrank ℂ Y)
    (hfree : ∀ x : X, x ≠ 0 → ∀ y : Y, y ≠ 0 → D x y ≠ 0) :
    Module.finrank ℂ Y+2 ≤ Module.finrank ℂ F := by
  classical
  let e := Module.finBasisOfFinrankEq ℂ X hX
  let T := D (e 0)
  let U := D (e 1)
  let V := D (e 2)
  have hInj (x : X) (hx : x≠0) : Function.Injective (D x) :=
    (injective_iff_map_eq_zero _).mpr fun y hy => by
      by_contra! h
      exact hfree x hx y h hy
  have hP (r : ℂ) : Function.Injective (U-r • T) := by
    have hx : e 1-r • e 0 ≠ 0 := by
      intro H
      have H' := congrArg (fun x => e.repr x 1) H
      simp [Basis.repr_self,Finsupp.single_apply,map_sub,map_smul] at H'
    simpa only [map_sub D,map_smul D] using hInj _ hx
  letI : Nontrivial Y := Module.finrank_pos_iff.mp hY
  have hLow := product_free_two_slice_target_dimension T U (hInj _ (e.ne_zero 0)) hP
  by_contra! hHigh
  have hF : Module.finrank ℂ F=Module.finrank ℂ Y+1 := by omega
  let b := Module.finBasis ℂ Y
  let f := Module.finBasisOfFinrankEq ℂ F hF
  let P := chartHomogeneousPencil b f T U V
  have hLine (r s : ℂ) (hr : r ≠ 0 ∨ s ≠ 0) : Function.Injective (r • U+s • V) := by
    have hx : r • e 1+s • e 2 ≠ 0 := by
      intro H
      have H1 := congrArg (fun x => e.repr x 1) H
      have H2 := congrArg (fun x => e.repr x 2) H
      simp [Basis.repr_self,Finsupp.single_apply,map_add,map_smul] at H1 H2
      exact hr.elim (fun h => h H1) (fun h => h H2)
    simpa only [map_add D,map_smul D] using hInj _ hx
  have hPinf := chart_at_infinity_injective_implies_minor_nonzero b f T U V hLine
  have hPdeg := chart_homogeneous_pencil_degree b f T U V
  let x : Empty → Fin 2 → ℂ := Empty.elim
  have hx : Function.Injective x := fun i => i.elim
  have hNoZero : zeroLocus (signedMaximalMinorIdeal (P.map dehomAtOne)) ⊆ Set.range x := by
    intro p hp
    have hp' : p ∈ zeroLocus (signedMaximalMinorIdeal (affineCoordinatePencil b f T U V)) := by
      simpa only [P,chart_homogeneous_pencil_dehomogenizes] using hp
    obtain ⟨y,hy,hy0⟩ := (affine_coordinate_pencil_zero_locus_iff_has_nonzero_slice_kernel b f T U V p).mp hp'
    have hn : e 0 + p 0 • e 1 + p 1 • e 2 ≠ 0 := by
      intro H
      have H' := congrArg (fun w => e.repr w 0) H
      simp [Basis.repr_self,Finsupp.single_apply,map_add,map_smul] at H'
    have H : D (e 0+p 0 • e 1+p 1 • e 2) y=0 := by
      simpa only [map_add D,map_smul D] using hy0
    exact False.elim (hfree _ hn y hy H)
  have hCon := actual_affine_pencil_conservation_of_clean_leading_layers P hPdeg hPinf x hx hNoZero
    (fun i => i.elim) (fun i => i.elim)
  have hc : 0 < (Module.finrank ℂ Y+1).choose 2 := Nat.choose_pos (by omega)
  have hh : 0 = (Module.finrank ℂ Y+1).choose 2 := by simpa using hCon
  omega

#print axioms product_free_bilinear_target_dimension_three_first
/-- Actual rank lower bound on a product-free rectangle with one
small factor. The target is the literal span of its Gram columns. -/
theorem product_free_rectangle_gram_dimension_of_factor_at_most_three
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (X : Submodule ℂ A) (Y : Submodule ℂ B)
    (hX : 0 < Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hSmall : Module.finrank ℂ X ≤ 3 ∨ Module.finrank ℂ Y ≤ 3)
    (hfree : ∀ a ∈ X, a ≠ 0 → ∀ b ∈ Y, b ≠ 0 → C a b ≠ 0) :
    Module.finrank ℂ X+Module.finrank ℂ Y-1 ≤ Module.finrank ℂ (gramSpan C X Y) := by
  let S := gramSpan C X Y
  let D : X →ₗ[ℂ] Y →ₗ[ℂ] S :=
    { toFun := fun x => ((C x).domRestrict Y).codRestrict S fun y =>
        Submodule.subset_span ⟨x,x.2,y,y.2,rfl⟩
      map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp)
      map_smul' := fun r x => LinearMap.ext fun z => Subtype.ext (by simp) }
  have hD (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0) : D x y ≠ 0 := by
    intro h
    exact hfree x x.2 (fun hn => hx (Subtype.ext hn)) y y.2 (fun hn => hy (Subtype.ext hn))
      (congrArg Subtype.val h)
  change Module.finrank ℂ X+Module.finrank ℂ Y-1 ≤ Module.finrank ℂ S
  rcases hSmall with h | h
  · by_cases h' : Module.finrank ℂ X = 3
    · have h := product_free_bilinear_target_dimension_three_first D h' hY hD
      omega
    · exact product_free_bilinear_target_dimension_of_small_first D hX hY (by omega) hD
  · by_cases h' : Module.finrank ℂ Y = 3
    · have H := product_free_bilinear_target_dimension_three_first D.flip h' hX
        (fun y hy x hx => hD x hx y hy)
      omega
    · have H := product_free_bilinear_target_dimension_of_small_first D.flip hY hX (by omega)
        (fun y hy x hx => hD x hx y hy)
      simpa only [add_comm (Module.finrank ℂ Y)] using H

#print axioms product_free_rectangle_gram_dimension_of_factor_at_most_three

/-- Exact source compression step without assuming a Segre bound,
whenever the maximal rectangle has a factor of dimension at most three.
The orthogonality/rank accounting uses the actual crossed Gram maps. -/
theorem maximal_actual_rectangle_factor_at_most_three_compression_step
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (d : ℕ)
    (hd : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U H : Submodule ℂ A) (hUH : IsCompl U H)
    (hp : 2 ≤ Module.finrank ℂ H) (hV : 0 < Module.finrank ℂ (zeroFiber C U))
    (hmax : ∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U)
    (hSmall : Module.finrank ℂ H ≤ 3 ∨ Module.finrank ℂ (zeroFiber C U) ≤ 3) :
    surplus C U + Module.finrank ℂ H ≤ d+1 ∧
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C U) := by
  have hFree (a : A) (ha : a ∈ H) (ha0 : a ≠ 0)
      (b : B) (hb : b ∈ zeroFiber C U) (hb0 : b ≠ 0) : C a b ≠ 0 :=
    maximal_fiber_no_product_zero C U H hUH.disjoint hmax ha ha0 hb hb0
  have hr := product_free_rectangle_gram_dimension_of_factor_at_most_three C H (zeroFiber C U)
    (by omega) hV hSmall hFree
  have budget := rectangle_rank_budget g (compressed_local_rank_bound_from_crossgram C Cp g) U H d hd hr
  have hCompl := Submodule.finrank_add_eq_of_isCompl hUH
  refine ⟨budget,?_⟩
  unfold CompressionStep
  omega

#print axioms maximal_actual_rectangle_factor_at_most_three_compression_step

/-- Under strict subcritical Gram rank and one local dimension at most
three, a genuine nonzero pair in a zero fiber exists. The target
dimension here is the actual Gram span, not the ambient target. -/
theorem exists_actual_product_zero_of_subcritical_rank_with_factor_at_most_three
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (hA : 0 < Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hSmall : Module.finrank ℂ A ≤ 3 ∨ Module.finrank ℂ B ≤ 3)
    (hSubcrit : Module.finrank ℂ (gramSpan C ⊤ ⊤) <
      Module.finrank ℂ A+Module.finrank ℂ B-1) :
    ∃ a : A, ∃ b : B, a ≠ 0 ∧ b ≠ 0 ∧ C a b=0 := by
  classical
  by_contra h
  have hFree (a : A) (_ : a ∈ (⊤ : Submodule ℂ A)) (ha : a ≠ 0)
      (b : B) (_ : b ∈ (⊤ : Submodule ℂ B)) (hb : b ≠ 0) : C a b ≠ 0 :=
    fun hz => h ⟨a,b,ha,hb,hz⟩
  have hRank := product_free_rectangle_gram_dimension_of_factor_at_most_three C ⊤ ⊤
    (by simpa only [finrank_top] using hA) (by simpa only [finrank_top] using hB)
    (by simpa only [finrank_top] using hSmall) hFree
  rw [finrank_top,finrank_top] at hRank
  omega

#print axioms exists_actual_product_zero_of_subcritical_rank_with_factor_at_most_three

/-- Full local zero-fiber descent in the strict subcritical regime
with either local dimension at most three, provided only the source's
rank-one obstruction. The zero pair, maximal coordinate subspace and
second-fiber budget are all constructed, not additional inputs. -/
theorem subcritical_small_local_crossed_gram_actual_zero_fiber_descent
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (d : ℕ)
    (hd : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hA : 0 < Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hSmall : Module.finrank ℂ A ≤ 3 ∨ Module.finrank ℂ B ≤ 3)
    (hSubcrit : Module.finrank ℂ (gramSpan C ⊤ ⊤) <
      Module.finrank ℂ A+Module.finrank ℂ B-1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (b₀ : B) (U H : Submodule ℂ A),
      b₀ ≠ 0 ∧ U = LinearMap.ker (C.flip b₀) ∧ IsCompl U H ∧
      0 < Module.finrank ℂ U ∧ 2 ≤ Module.finrank ℂ H ∧
      0 < Module.finrank ℂ (zeroFiber C U) ∧
      (∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U) ∧
      surplus C U + Module.finrank ℂ H ≤ d+1 ∧
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C U) := by
  have hz := exists_actual_product_zero_of_subcritical_rank_with_factor_at_most_three
    C hA hB hSmall hSubcrit
  obtain ⟨b₀,U,H,hb₀,hU,hComp,hUpos,hH,hV,hmax⟩ := choose_maximal_actual_first_zero_fiber C hz htwo
  have hSmall' : Module.finrank ℂ H ≤ 3 ∨ Module.finrank ℂ (zeroFiber C U) ≤ 3 := by
    rcases hSmall with h|h
    · exact Or.inl ((Submodule.finrank_le H).trans h)
    · exact Or.inr ((Submodule.finrank_le (zeroFiber C U)).trans h)
  obtain ⟨hbudget,hStep⟩ := maximal_actual_rectangle_factor_at_most_three_compression_step
    C Cp g d hd U H hComp hH hV hmax hSmall'
  exact ⟨b₀,U,H,hb₀,hU,hComp,hUpos,hH,hV,hmax,hbudget,hStep⟩

#print axioms subcritical_small_local_crossed_gram_actual_zero_fiber_descent

/-- Literal matrix form of the verified small-local zero-fiber branch:
product-freeness supplies the rank-one obstruction, and no zero pair,
maximal rectangle or projective dimension estimate is supplied. -/
theorem literal_product_free_subcritical_small_local_zero_fiber_descent
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (d : ℕ)
    (hd : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hA : 0 < Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hSmall : Module.finrank ℂ A ≤ 3 ∨ Module.finrank ℂ B ≤ 3)
    (hSubcrit : Module.finrank ℂ (gramSpan C ⊤ ⊤) <
      Module.finrank ℂ A+Module.finrank ℂ B-1)
    (e : Basis I ℂ A) (f : Basis J ℂ B) (M : Matrix (I × J) (I × J) ℂ)
    (hM : M = actualGramMatrix (fun p : I × J => C (e p.1) (f p.2)))
    (productFree : ∀ (q : I → ℂ) (r : J → ℂ),
      (fun p : I × J => q p.1*r p.2) ≠ 0 →
      (fun p : I × J => q p.1*r p.2) ∉ LinearMap.range M.mulVecLin)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0) :
    ∃ (b₀ : B) (U H : Submodule ℂ A),
      b₀ ≠ 0 ∧ U = LinearMap.ker (C.flip b₀) ∧ IsCompl U H ∧
      0 < Module.finrank ℂ (zeroFiber C U) ∧
      surplus C U + Module.finrank ℂ H ≤ d+1 ∧
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C U) := by
  have htwo := product_free_range_excludes_nonzero_rank_one_second_slices C Cp g e f M hM productFree fullB
  obtain ⟨b₀,U,H,hb₀,hU,hComp,_,_,hV,_,hcost,hStep⟩ :=
    subcritical_small_local_crossed_gram_actual_zero_fiber_descent
      C Cp g d hd hA hB hSmall hSubcrit htwo
  exact ⟨b₀,U,H,hb₀,hU,hComp,hV,hcost,hStep⟩

#print axioms literal_product_free_subcritical_small_local_zero_fiber_descent

/-- Slicing any first dimension at least three to an actual
three-dimensional span gives a universal two-unit target increment. -/
theorem product_free_bilinear_target_dimension_three_subslice
    {X Y F : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (D : X →ₗ[ℂ] Y →ₗ[ℂ] F)
    (hX : 3 ≤ Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hfree : ∀ x : X, x ≠ 0 → ∀ y : Y, y ≠ 0 → D x y ≠ 0) :
    Module.finrank ℂ Y + 2 ≤ Module.finrank ℂ F := by
  let e := Module.finBasis ℂ X
  let f : Fin 3 ↪ Fin (Module.finrank ℂ X) := Fin.castLEEmb hX
  let W := Submodule.span ℂ (Set.range (e ∘ f))
  have hI : LinearIndependent ℂ (e ∘ f) := e.linearIndependent.comp f f.injective
  have hDim : Module.finrank ℂ W=3 := by
    rw [finrank_span_eq_card hI,Fintype.card_fin]
  apply product_free_bilinear_target_dimension_three_first (D.comp W.subtype) hDim hY
  intro x hx y hy
  exact hfree x (fun h => hx (Subtype.ext h)) y hy

/-- The source obtains a genuine nonzero product-zero pair in every
three-or-higher first dimension at rank at most n+1, not merely
when the dimension is exactly three. -/
theorem actual_product_zero_exists_of_second_surplus_at_most_one
    {X Y F : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (D : X →ₗ[ℂ] Y →ₗ[ℂ] F)
    (hX : 3 ≤ Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hF : Module.finrank ℂ F ≤ Module.finrank ℂ Y+1) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ D x y=0 := by
  classical
  by_contra h
  have hFree (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0) : D x y ≠ 0 := fun hxy =>
    h ⟨x,y,hx,hy,hxy⟩
  have hi := product_free_bilinear_target_dimension_three_subslice D hX hY hFree
  omega

#print axioms product_free_bilinear_target_dimension_three_subslice
#print axioms actual_product_zero_exists_of_second_surplus_at_most_one

/-- Even outside the completely verified ≤3-factor case, choosing
three actual first directions gives the full second dimension +2
rank bound for a rectangle with no product zero. -/
theorem product_free_rectangle_three_direction_rank_lower
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (X : Submodule ℂ A) (Y : Submodule ℂ B)
    (hX : 3 ≤ Module.finrank ℂ X) (hY : 0 < Module.finrank ℂ Y)
    (hfree : ∀ a ∈ X, a ≠ 0 → ∀ b ∈ Y, b ≠ 0 → C a b ≠ 0) :
    Module.finrank ℂ Y+2 ≤ Module.finrank ℂ (gramSpan C X Y) := by
  let S := gramSpan C X Y
  let D : X →ₗ[ℂ] Y →ₗ[ℂ] S :=
    { toFun := fun x => ((C x).domRestrict Y).codRestrict S fun y =>
        Submodule.subset_span ⟨x,x.2,y,y.2,rfl⟩
      map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp)
      map_smul' := fun r x => LinearMap.ext fun z => Subtype.ext (by simp) }
  have hD (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0) : D x y ≠ 0 := by
    intro h
    exact hfree x x.2 (fun hn => hx (Subtype.ext hn)) y y.2 (fun hn => hy (Subtype.ext hn))
      (congrArg Subtype.val h)
  exact product_free_bilinear_target_dimension_three_subslice D hX hY hD

/-- A largest first zero fiber of codimension at least three leaves
at least two units of surplus in the orthogonal rectangle. -/
theorem actual_maximal_large_codimension_budget_loses_two_surplus
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (d : ℕ)
    (hd : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U H : Submodule ℂ A) (hUH : IsCompl U H)
    (hp : 3 ≤ Module.finrank ℂ H) (hV : 0 < Module.finrank ℂ (zeroFiber C U))
    (hmax : ∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U) :
    surplus C U + 2 ≤ d := by
  have hFree (a : A) (ha : a ∈ H) (ha0 : a ≠ 0)
      (b : B) (hb : b ∈ zeroFiber C U) (hb0 : b ≠ 0) : C a b ≠ 0 :=
    maximal_fiber_no_product_zero C U H hUH.disjoint hmax ha ha0 hb hb0
  have hr := product_free_rectangle_three_direction_rank_lower C H (zeroFiber C U) hp hV hFree
  have hOrth := gramSpan_disjoint_of_vanishing g H U (zeroFiber C U) le_rfl
  have hsum := Submodule.finrank_add_finrank_le_of_disjoint hOrth
  have hq := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp g) U
  have hv := Submodule.finrank_le (zeroFiber C U)
  unfold surplus localRankB at *
  omega

#print axioms product_free_rectangle_three_direction_rank_lower
#print axioms actual_maximal_large_codimension_budget_loses_two_surplus

/-- Unconditional actual surplus-one zero-fiber geometry in arbitrary
first and second dimensions (first dimension at least three).
The maximal fiber has codimension exactly two and zero surplus. -/
theorem actual_surplus_one_maximal_zero_fiber_exactly_two
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : 3 ≤ Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (b₀ : B) (U H : Submodule ℂ A),
      b₀ ≠ 0 ∧ U=LinearMap.ker (C.flip b₀) ∧ IsCompl U H ∧
      0 < Module.finrank ℂ U ∧ Module.finrank ℂ H=2 ∧ surplus C U=0 ∧
      0 < Module.finrank ℂ (zeroFiber C U) ∧
      (∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U) := by
  have hz := actual_product_zero_exists_of_second_surplus_at_most_one C hA hB hE.le
  obtain ⟨b,U,H,hb,hU,hcomp,hu,hp,hv,hmax⟩ := choose_maximal_actual_first_zero_fiber C hz htwo
  have hp2 : Module.finrank ℂ H=2 := by
    by_contra! hn
    have hbad := actual_maximal_large_codimension_budget_loses_two_surplus C Cp g 1 hE U H hcomp
      (by omega) hv hmax
    omega
  have hBudget := (maximal_actual_rectangle_small_factor_compression_step C Cp g 1 hE U H hcomp
    hp hv hmax (Or.inl hp2.le)).1
  exact ⟨b,U,H,hb,hU,hcomp,hu,hp2,by omega,hv,hmax⟩

#print axioms actual_surplus_one_maximal_zero_fiber_exactly_two

end PPTRank
