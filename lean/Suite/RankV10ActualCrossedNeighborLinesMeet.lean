import Suite.RankLineConcurrency
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2400000
/-- Local corrected columns at neighboring nodes give meeting correction
lines via the literal mixed crossed Gram identity. -/
theorem actual_crossed_local_gram_corrections_force_neighbor_lines_meet
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (O : Submodule ℂ A) (h : A)
    (x y u v : O) (X Y : Submodule ℂ B)
    (J : Submodule ℂ E)
    (hJ : J=Submodule.span ℂ {z | ∃ (a : O) (b : Y), z=C a b})
    (hOld : ∀ (a : O) (b : Y), C a b∈S)
    (hOldp : ∀ (a : O) (b : X), Cp a b∈Sp)
    (hCorr : ∀ b∈X, (S.orthogonalProjection (C h b):E)=C u b)
    (hCorrp : ∀ b∈Y, (Sp.orthogonalProjection (Cp h b):E')=Cp v b)
    (direction : ∀ z : O, (∀ b∈X, C z b∈Jᗮ) →
      z∈Submodule.span ℂ ({x,y}:Set O)) :
    ∃ p : O, p∈affineLine (K:=ℂ) u x ∧ p∈affineLine (K:=ℂ) v y := by
  classical
  have hDiff : ∀ b∈X, C (u-v:O) b∈Jᗮ := by
    intro b hb
    let f : E →ₗ[ℂ] ℂ := (innerSL ℂ (C (u-v:O) b)).toLinearMap
    have hSpan : J≤LinearMap.ker f := by
      rw [hJ]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,c,rfl⟩
      have H := (Submodule.mem_orthogonal S _).mp
        (S.sub_orthogonalProjection_mem_orthogonal (C h b)) (C a c) (hOld a c)
      change ⟪C a c,C h b-(S.orthogonalProjection (C h b):E)⟫_ℂ=0 at H
      rw [inner_sub_right,sub_eq_zero,hCorr b hb] at H
      have Hp := (Submodule.mem_orthogonal Sp _).mp
        (Sp.sub_orthogonalProjection_mem_orthogonal (Cp h c)) (Cp a b) (hOldp a ⟨b,hb⟩)
      change ⟪Cp a b,Cp h c-(Sp.orthogonalProjection (Cp h c):E')⟫_ℂ=0 at Hp
      rw [inner_sub_right,sub_eq_zero,hCorrp c c.2] at Hp
      have G := g a h b c
      have G' := g a v b c
      change ⟪Cp a b,Cp h c⟫_ℂ=⟪C h b,C a c⟫_ℂ at G
      change ⟪Cp a b,Cp v c⟫_ℂ=⟪C v b,C a c⟫_ℂ at G'
      have hc : ⟪C u b,C a c⟫_ℂ=⟪C h b,C a c⟫_ℂ := by
        calc
          _ = star ⟪C a c,C u b⟫_ℂ := (inner_conj_symm _ _).symm
          _ = star ⟪C a c,C h b⟫_ℂ := congrArg star H.symm
          _ = _ := inner_conj_symm _ _
      have he := hc.trans (G.symm.trans (Hp.trans G'))
      apply LinearMap.mem_ker.mpr
      change ⟪C ((u-v:O):A) b,C a c⟫_ℂ=0
      rw [show ((u-v:O):A)=(u:A)-(v:A) from rfl,
        map_sub,LinearMap.sub_apply,inner_sub_left,he,sub_self]
    exact (Submodule.mem_orthogonal' _ _).mpr fun z hz => LinearMap.mem_ker.mp (hSpan hz)
  obtain ⟨s,t,H⟩ := Submodule.mem_span_pair.mp (direction (u-v) hDiff)
  refine ⟨u+(-s) • x,⟨-s,rfl⟩,⟨t,?_⟩⟩
  rw [neg_smul]
  have G : u-v=s • x+t • y := H.symm
  calc
    u+-(s • x) = (u-v)-s • x+v := by abel
    _ = v+t • y := by rw [G]; abel
#print axioms actual_crossed_local_gram_corrections_force_neighbor_lines_meet
end PPTRank
