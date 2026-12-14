import Suite.RankV10LiteralFullOneSided
import Suite.RankV10ActualOneSidedExtensionProjectedPairing
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4700000
/-- Literal one-column rigidity inside the actual retained old Gram
subspaces. The same first-vector correction zeroes both projected
columns, rather than merely identifying abstract model operators. -/
theorem literal_three_by_n_product_free_ambient_one_sided_rigidity
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (O : Submodule ℂ A) (Q : Submodule ℂ B) [Nontrivial Q] (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (C₀ : O→ₗ[ℂ] Q→ₗ[ℂ] S) (Cp₀ : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp)
    (hOld : ∀ (a : O) (b : Q),(C₀ a b:E)=C a b ∧ (Cp₀ a b:E')=Cp a b)
    (hA : Module.finrank ℂ O=3)
    (fullA : ∀ a,(∀ b,C₀ a b=0)→a=0)
    (fullB : ∀ b,(∀ a,C₀ a b=0)→b=0)
    (d : Basis (Fin 3) ℂ O) (e : Basis (Fin (Module.finrank ℂ Q)) ℂ Q)
    (hSpanC : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C₀ (d p.1) (e p.2)))=⊤)
    (hSpanCp : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Cp₀ (d p.1) (e p.2)))=⊤)
    (M : Matrix (Fin 3×Fin (Module.finrank ℂ Q)) (Fin 3×Fin (Module.finrank ℂ Q)) ℂ)
    (hM : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C₀ (d p.1) (e p.2)))
    (hRank : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ Q+1)
    (free : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ Q)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)∉LinearMap.range M.mulVecLin)
    (h : A) :
    ∃ u : O, ∀ b : Q, S.orthogonalProjection (C (h-u) b)=0 ∧ Sp.orthogonalProjection (Cp (h-u) b)=0 := by
  classical
  obtain ⟨W,Wp,D,Dp,gW,oldW,extW,mixW⟩ := actual_one_sided_extension_projected_pairing C Cp g O Q S Sp
    (fun a b => (hOld a b).1 ▸ (C₀ a b).2) (fun a b => (hOld a b).2 ▸ (Cp₀ a b).2) h
  have he : W=C₀ := by
    ext a b
    exact (oldW a b).1.trans (hOld a b).1.symm
  have hep : Wp=Cp₀ := by
    ext a b
    exact (oldW a b).2.trans (hOld a b).2.symm
  subst W Wp
  obtain ⟨u,hu,hup⟩ := literal_three_by_n_product_free_projected_one_sided_rigidity C₀ Cp₀ gW hA fullA fullB d e hSpanC hSpanCp M hM hRank free D Dp mixW
  refine ⟨u,fun b => ⟨?_,?_⟩⟩
  · have H := (extW b).1.symm.trans (hu b)
    rw [map_sub,LinearMap.sub_apply,map_sub,H,←(hOld u b).1]
    have G := Submodule.orthogonalProjection_eq_self_iff.mpr (C₀ u b).2
    exact sub_eq_zero.mpr (Subtype.ext G.symm)
  · have H := (extW b).2.symm.trans (hup b)
    rw [map_sub,LinearMap.sub_apply,map_sub,H,←(hOld u b).2]
    have G := Submodule.orthogonalProjection_eq_self_iff.mpr (Cp₀ u b).2
    exact sub_eq_zero.mpr (Subtype.ext G.symm)
#print axioms literal_three_by_n_product_free_ambient_one_sided_rigidity
end PPTRank
