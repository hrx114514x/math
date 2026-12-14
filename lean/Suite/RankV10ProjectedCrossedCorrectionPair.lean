import Suite.RankV10ActualRigidityFinishZeroFiberCover
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 4600000
/-- Old projected columns with the actual crossed pairing admit no
independent primed correction once the unprimed one is chosen. -/
theorem projected_crossed_correction_transfers_to_primed
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E') (g : CrossGram (fun a b => C a b) Cp)
    (K : Submodule ℂ B) (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (hDp : ∀ w∈K, Dp w∈Submodule.span ℂ {z | ∃ a b, b∈K ∧ z=Cp a b})
    (u : A) (corr : ∀ v∈K, D v=C u v) :
    ∀ w∈K, Dp w=Cp u w := by
  let L := Submodule.span ℂ {z | ∃ a b, b∈K ∧ z=Cp a b}
  intro w hw
  let v := Dp w-Cp u w
  have hv : v∈L := L.sub_mem (hDp w hw) (Submodule.subset_span ⟨u,w,hw,rfl⟩)
  have hAll (a : A) (b : B) (hb : b∈K) : ⟪Cp a b,v⟫_ℂ=0 := by
    have H := mix b w a
    rw [corr b hb,←g] at H
    change ⟪Cp a b,Dp w-Cp u w⟫_ℂ=0
    rw [inner_sub_right,H,sub_self]
  have hOr : v∈Lᗮ := by
    apply (Submodule.mem_orthogonal L _).mpr
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ⟪z,v⟫_ℂ=0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a,b,hb,rfl⟩; exact hAll a b hb
    · simp
    · intro x y _ _ hx hy; simp [inner_add_left,hx,hy]
    · intro c x _ hx; simp [inner_smul_left,hx]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal L _).mp hOr _ hv))

/-- Pairing the two actual selected local corrections on neighboring
fibers makes their difference annihilate the entire other old fiber. -/
theorem projected_crossed_corrections_difference_annihilates_neighbor
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E') (g : CrossGram (fun a b => C a b) Cp)
    (K T : Submodule ℂ B) (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (u v : A) (hu : ∀ b∈K, D b=C u b) (hv : ∀ b∈T, Dp b=Cp v b) :
    ∀ b∈K, C (u-v) b∈(gramSpan C ⊤ T)ᗮ := by
  intro b hb
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro z hz
  refine Submodule.span_induction (p := fun z _ => ⟪C (u-v) b,z⟫_ℂ=0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a,_,y,hy,rfl⟩
    rw [map_sub,LinearMap.sub_apply,inner_sub_left,←hu b hb,mix,hv y hy,g,sub_self]
  · simp
  · intro x y _ _ hx hy; simp only [inner_add_right,hx,hy,add_zero]
  · intro r x _ hx; simp only [inner_smul_right,hx,mul_zero]
#print axioms projected_crossed_correction_transfers_to_primed
#print axioms projected_crossed_corrections_difference_annihilates_neighbor
end PPTRank
