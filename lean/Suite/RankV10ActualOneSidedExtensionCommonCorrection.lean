import Suite.RankV10ActualRankNSuccOneSidedRigidity
import Suite.RankV10ActualOneSidedExtensionProjectedPairing
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4700000
/-- Literal one-column rigidity inside the actual retained old Gram
subspaces. The same first-vector correction zeroes both projected
columns, rather than merely identifying abstract model operators. -/
theorem actual_one_sided_extension_has_common_first_correction
    {A B E E' J : Type} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (O : Submodule ℂ A) (Q : Submodule ℂ B) (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (C₀ : O→ₗ[ℂ] Q→ₗ[ℂ] S) (Cp₀ : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp)
    (hOld : ∀ (a : O) (b : Q),(C₀ a b:E)=C a b ∧ (Cp₀ a b:E')=Cp a b)
    (hA : Module.finrank ℂ O=3) (hE : Module.finrank ℂ S=Module.finrank ℂ Q+1)
    (hEp : Module.finrank ℂ Sp=Module.finrank ℂ Q+1)
    (htwo : ∀ b : Q, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C₀.flip b)))
    (x : J → O) (hx : ∀ i,x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hK : ∀ i, LinearMap.ker (C₀ (x i))≠⊥)
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C₀ (x i)))<Module.finrank ℂ Q)
    (hAll : ∀ a, a≠0 → ¬ Function.Injective (C₀ a) → ∃ j, a∈Submodule.span ℂ {x j})
    (count : (∑ j,(Module.finrank ℂ (LinearMap.ker (C₀ (x j)))+1).choose 2)=
      (Module.finrank ℂ Q+1).choose 2)
    (d : Basis (Fin 3) ℂ O) (e : Basis (Fin (Module.finrank ℂ Q)) ℂ Q)
    (hn : 0<Module.finrank ℂ Q)
    (full : gramSpan C₀ ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin (Module.finrank ℂ Q) → ℂ,
      let v : Fin 3 × Fin (Module.finrank ℂ Q) → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin (Module.finrank ℂ Q) => C₀ (d p.1) (e p.2))).mulVecLin)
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
  obtain ⟨u,hu,hup⟩ := actual_rank_n_succ_one_sided_rigidity C₀ Cp₀ gW hA hE hEp htwo x hx hx' hK hSmall hAll count d e hn full free D Dp mixW
  refine ⟨u,fun b => ⟨?_,?_⟩⟩
  · have H := (extW b).1.symm.trans (hu b)
    rw [map_sub,LinearMap.sub_apply,map_sub,H,←(hOld u b).1]
    have G := Submodule.orthogonalProjection_eq_self_iff.mpr (C₀ u b).2
    exact sub_eq_zero.mpr (Subtype.ext G.symm)
  · have H := (extW b).2.symm.trans (hup b)
    rw [map_sub,LinearMap.sub_apply,map_sub,H,←(hOld u b).2]
    have G := Submodule.orthogonalProjection_eq_self_iff.mpr (Cp₀ u b).2
    exact sub_eq_zero.mpr (Subtype.ext G.symm)
#print axioms actual_one_sided_extension_has_common_first_correction
end PPTRank
