import Suite.RankV10ActualRigidityFinishZeroFiberCover
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 4200000
/-- The two old zero-fiber covers make one concurrent correction a
global paired correction, using only the actual mixed crossed pairing. -/
theorem projected_concurrent_correction_agrees_on_all_second_inputs
    {A B E E' J : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (K : J→Submodule ℂ B) (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (cover : (⨆ j,gramSpan C ⊤ (K j))=⊤)
    (coverp : (⨆ j,Submodule.span ℂ {z | ∃ a b, b∈K j ∧ z=Cp a b})=⊤)
    (u : A) (corr : ∀ j v, v∈K j → D v=C u v)
    (corrp : ∀ j w, w∈K j → Dp w=Cp u w) :
    (∀ v,D v=C u v) ∧ (∀ w,Dp w=Cp u w) := by
  constructor
  · intro b
    let z := D b-C u b
    have H (j : J) : gramSpan C ⊤ (K j)≤(Submodule.span ℂ {z})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,w,hw,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪D b-C u b,C a w⟫_ℂ=0
      rw [inner_sub_left,mix,corrp j w hw,g,sub_self]
    have h := iSup_le H
    rw [cover] at h
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h (Submodule.mem_top (x:=z)))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  · intro b
    let z := Dp b-Cp u b
    have H (j : J) : Submodule.span ℂ {z | ∃ a v, v∈K j ∧ z=Cp a v}≤(Submodule.span ℂ {z})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,w,hw,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      change ⟪Cp a w,Dp b-Cp u b⟫_ℂ=0
      have hm := mix w b a
      rw [corr j w hw,←g] at hm
      rw [inner_sub_right,hm,sub_self]
    have h := iSup_le H
    rw [coverp] at h
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h (Submodule.mem_top (x:=z)))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
#print axioms projected_concurrent_correction_agrees_on_all_second_inputs
end PPTRank
