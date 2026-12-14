import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 3100000
/-- Literal one-sided rigidity finish. If corrected primed projection
vanishes on every old zero fiber, crossing forces its partner's added
columns to vanish over the whole second space, since old normal spaces
span the entire old Gram output. -/
theorem actual_zero_fiber_cover_kills_corrected_added_projection
    {A B E E' I : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A → B → E) (Cp : A → B → E')
    (g : CrossGram C Cp) (O : Submodule ℂ A) (h : A)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (Y : I → Submodule ℂ B) (L : I → Submodule ℂ E)
    (hL : ∀ i, L i=Submodule.span ℂ {z | ∃ (a : O) (b : Y i), z=C a b})
    (hSpan : (⨆ i,L i)=S)
    (hS : ∀ (a : O) b, C a b∈S)
    (hSp : ∀ (a : O) b, Cp a b∈Sp)
    (hz : ∀ i b, b∈Y i → Sp.orthogonalProjection (Cp h b)=0) :
    ∀ b, S.orthogonalProjection (C h b)=0 := by
  intro b
  let v : E := S.orthogonalProjection (C h b)
  have hPerp (i : I) : L i ≤ (ℂ ∙ v)ᗮ := by
    rw [hL]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,t,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have Hp := (Submodule.mem_orthogonal Sp _).mp
      (Sp.sub_orthogonalProjection_mem_orthogonal (Cp h t)) (Cp a b) (hSp a b)
    change ⟪Cp a b,Cp h t-(Sp.orthogonalProjection (Cp h t):E')⟫_ℂ=0 at Hp
    rw [hz i t t.2,Submodule.coe_zero,sub_zero] at Hp
    have H := (Submodule.mem_orthogonal S _).mp
      (S.sub_orthogonalProjection_mem_orthogonal (C h b)) (C a t) (hS a t)
    change ⟪C a t,C h b-v⟫_ℂ=0 at H
    rw [inner_sub_right,sub_eq_zero] at H
    have G := g a h b t
    change ⟪Cp a b,Cp h t⟫_ℂ=⟪C h b,C a t⟫_ℂ at G
    rw [←inner_conj_symm,←H,←inner_conj_symm,←G,Hp,map_zero]
    exact map_zero _
  have hLe : S ≤ (ℂ ∙ v)ᗮ := hSpan ▸ iSup_le hPerp
  have hv : v∈S := (S.orthogonalProjection (C h b)).2
  have he : ⟪v,v⟫_ℂ=0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hLe hv)
  exact Subtype.ext (inner_self_eq_zero.mp he)
#print axioms actual_zero_fiber_cover_kills_corrected_added_projection
end PPTRank
