import Suite.RankV10FirstSideCorrectionAssembly

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

/-- Literal crossing propagates equality of projected primed rows
on all old zero fibers to equality of the entire projected
unprimed rows, provided the old fiber images span the old Gram
space. This is the final Gram cancellation in one-sided rigidity. -/
theorem projected_primed_fiber_rows_control_whole_unprimed_rows
    {F B E E' I : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : F →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : F → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (A : Submodule ℂ F) (W : Submodule ℂ E) (W' : Submodule ℂ E')
    (S : I → Set B)
    (hW' : ∀ a ∈ A, ∀ b, Cp a b ∈ W')
    (hSpan : Submodule.span ℂ {q : E | ∃ a ∈ A, ∃ i w, w ∈ S i ∧ C a w=q} = W)
    (h u : F)
    (hc : ∀ i w, w ∈ S i → W'.orthogonalProjection (Cp h w) = W'.orthogonalProjection (Cp u w)) :
    ∀ b, W.orthogonalProjection (C h b) = W.orthogonalProjection (C u b) := by
  classical
  intro b
  let p := W.orthogonalProjection (C h b)
  let q := W.orthogonalProjection (C u b)
  let Δ : W := p-q
  have hW (a:F) (ha : a ∈ A) (i:I) (w:B) (hw : w ∈ S i) : C a w ∈ W :=
    hSpan ▸ Submodule.subset_span ⟨a,ha,i,w,hw,rfl⟩
  have hleft (v : E) (a : W) :
      inner (𝕜 := ℂ) ((W.orthogonalProjection v : W):E) (a:E) = inner (𝕜 := ℂ) v (a:E) := by
    have h := W.orthogonalProjection_inner_eq_zero v (a:E) a.2
    rw [inner_sub_left,sub_eq_zero] at h
    exact h.symm
  have hright (v : E') (a : W') :
      inner (𝕜 := ℂ) (a:E') ((W'.orthogonalProjection v : W'):E') = inner (𝕜 := ℂ) (a:E') v := by
    have h := W'.orthogonalProjection_inner_eq_zero v (a:E') a.2
    rw [inner_sub_left,sub_eq_zero] at h
    rw [← inner_conj_symm (a:E') _,← inner_conj_symm (a:E') v,h]
  have hbase (a:F) (ha : a ∈ A) (i:I) (w:B) (hw : w ∈ S i) :
      inner (𝕜 := ℂ) (Δ:E) (C a w) = 0 := by
    have l₁ := hleft (C h b) ⟨C a w,hW a ha i w hw⟩
    have l₂ := hleft (C u b) ⟨C a w,hW a ha i w hw⟩
    have r₁ := hright (Cp h w) ⟨Cp a b,hW' a ha b⟩
    have r₂ := hright (Cp u w) ⟨Cp a b,hW' a ha b⟩
    change inner (𝕜 := ℂ) ((p:E)-(q:E)) (C a w) = 0
    rw [inner_sub_left,l₁,l₂,← g a h b w,← g a u b w,← r₁,← r₂,hc i w hw,sub_self]
  have hAll (z : E) (hm : z ∈ Submodule.span ℂ {q : E | ∃ a ∈ A, ∃ i w, w ∈ S i ∧ C a w=q}) :
      inner (𝕜 := ℂ) (Δ:E) z = 0 := by
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,ha,i,w,hw,rfl⟩ := hz
      exact hbase a ha i w hw
    | zero => simp
    | add u v _ _ hu hv => simp [inner_add_right,hu,hv]
    | smul r u _ hu => simp [inner_smul_right,hu]
  have hd : inner (𝕜 := ℂ) (Δ:E) (Δ:E) = 0 := hAll Δ (hSpan.symm ▸ Δ.2)
  have hz : Δ = 0 := Subtype.ext ((@inner_self_eq_zero ℂ _ _ _ _).mp hd)
  exact sub_eq_zero.mp hz

#print axioms projected_primed_fiber_rows_control_whole_unprimed_rows
end PPTRank
