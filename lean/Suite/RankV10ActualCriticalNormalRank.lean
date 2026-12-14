import Suite.RankV10ProductZeroDifferential
namespace PPTRank
open scoped InnerProductSpace

/-- At each genuine zero of the critical crossed-Gram operator, the
normal rank is m+b−1−k and at least m, because the second slice is not
identically zero. This is the exact local vanishing cutoff needed for
the affine Koszul filtration. -/
theorem critical_crossed_gram_actual_normal_rank_cutoff
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ x,(∀ y,C x y=0)→x=0)
    (max : ∀ y,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤1)
    (x : A) (y : B) (hx : x≠0) (hy : y≠0) (hz : C x y=0) :
    Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y))+
      Module.finrank ℂ (LinearMap.ker (C x))+1=
      Module.finrank ℂ A+Module.finrank ℂ B ∧
    Module.finrank ℂ A≤Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) := by
  have hK : 0<Module.finrank ℂ (LinearMap.ker (C.flip y)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hz⟩,fun H => hx (congrArg Subtype.val H)⟩
  have hK' := max y hy
  have hRank : 0<Module.finrank ℂ (LinearMap.range (C x)) := by
    have hL : ∃ y,C x y≠0 := by
      by_contra h
      push_neg at h
      exact hx (full x h)
    obtain ⟨z,hz'⟩ := hL
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨C x z,LinearMap.mem_range_self _ _⟩,fun H => hz' (congrArg Subtype.val H)⟩
  have hA := LinearMap.finrank_range_add_finrank_ker (C.flip y)
  have hB := LinearMap.finrank_range_add_finrank_ker (C x)
  rw [(crossed_gram_product_zero_differential C Cp g x y hz).2]
  exact ⟨by omega,by omega⟩

#print axioms critical_crossed_gram_actual_normal_rank_cutoff
end PPTRank
