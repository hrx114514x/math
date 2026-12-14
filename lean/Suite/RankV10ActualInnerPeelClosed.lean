import Suite.RankV10ActualInnerPeelUpper
import Suite.RankV10ActualPureSecondPeelingExists
import Suite.RankV10ThreeByNPrimitivePrimedRank

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 3500000

section
variable {A B E E' : Type}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- Apply the three-by-q classification to the actual retained
full-support rectangle, by restricting both Gram codomains to their
generated spans without changing any Gram inner products. -/
theorem actual_inner_retained_three_primed_upper
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1)
    (hA : Module.finrank ℂ A=3)
    (hThree : 3≤Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' P.retained).comp C))) :
    Module.finrank ℂ (primedOldSpan (fun a (b : P.retained)=>Cp a b) ⊤)≤
      Module.finrank ℂ P.retained+1 := by
  classical
  let R := P.retained
  let D := (LinearMap.domRestrict' R).comp C
  let Dp (a : A) := (LinearMap.domRestrict' R) (Cp a)
  let S := gramSpan D ⊤ ⊤
  let S' := primedOldSpan (fun a b=>Dp a b) (⊤ : Submodule ℂ A)
  have hS (a : A) (b : R) : D a b∈S :=
    Submodule.subset_span ⟨a,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  have hS' (a : A) (b : R) : Dp a b∈S' :=
    Submodule.subset_span ⟨a,Submodule.mem_top,b,rfl⟩
  let F : A→ₗ[ℂ] R→ₗ[ℂ] S :=
    { toFun := fun a=>(D a).codRestrict S (hS a)
      map_add' := by intro x y; ext b; exact DFunLike.congr_fun (map_add D x y) b
      map_smul' := by intro t x; ext b; exact DFunLike.congr_fun (map_smul D t x) b }
  let Fp (a : A) := (Dp a).codRestrict S' (hS' a)
  have hF (a : A) (b : R) : (F a b:E)=D a b := rfl
  have hFp (a : A) (b : R) : (Fp a b:E')=Dp a b := rfl
  have G : CrossGram (fun a b=>F a b) (fun a b=>Fp a b) := by
    intro x z y w
    rw [Submodule.coe_inner,Submodule.coe_inner,hFp,hFp,hF,hF]
    exact g x z y w
  obtain ⟨hB,hdS⟩ := actual_inner_peel_retains_full_second_and_rank_one_surplus C P U hOld hFull hRank ⊤ le_top
  have hShape : Module.finrank ℂ S=Module.finrank ℂ R+1 := hdS
  have hInj : LinearMap.ker D=⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have Hd := D.finrank_range_add_finrank_ker
    change 3≤Module.finrank ℂ (LinearMap.range D) at hThree
    omega
  have hFA : ∀ a,(∀ b,F a b=0)→a=0 := by
    intro a ha
    have h : a∈LinearMap.ker D := by
      apply LinearMap.mem_ker.mpr
      ext b
      exact congrArg Subtype.val (ha b)
    rw [hInj,Submodule.mem_bot] at h
    exact h
  have hFB : ∀ b,(∀ a,F a b=0)→b=0 := by
    intro b hb
    have h : b∈zeroFiber D ⊤ := mem_zeroFiber.mpr (fun a _=>congrArg Subtype.val (hb a))
    change zeroFiber D ⊤=⊥ at hB
    rw [hB,Submodule.mem_bot] at h
    exact h
  have hTwo (b : R) (hb : b≠0) : 2≤Module.finrank ℂ (LinearMap.range (F.flip b)) := by
    have H : C.flip (b:B) = S.subtype.comp (F.flip b) := by ext a; rfl
    have H' := P.retained_large b hb
    rw [H,LinearMap.range_comp] at H'
    exact H'.trans_eq (Submodule.equivMapOfInjective S.subtype S.subtype_injective _).finrank_eq.symm
  have hNontrivial : ∃ b : R,b≠0 := by
    obtain ⟨x,hx⟩:=Module.finrank_pos_iff_exists_ne_zero.mp (show 0<Module.finrank ℂ A by omega)
    by_contra! H
    apply hx
    apply hFA
    intro b
    rw [H b,map_zero]
  letI : Nontrivial R := ⟨⟨hNontrivial.choose,0,hNontrivial.choose_spec⟩⟩
  let a := Module.finBasis ℂ A
  let b := Module.finBasis ℂ R
  have hSpan : Submodule.span ℂ (Set.range (fun p : Fin (Module.finrank ℂ A)×Fin (Module.finrank ℂ R)=>
      F (a p.1) (b p.2)))=⊤ := by
    apply Submodule.map_injective_of_injective (f:=S.subtype) S.subtype_injective
    rw [Submodule.map_span,←Set.range_comp,Submodule.map_top,Submodule.range_subtype]
    change Submodule.span ℂ (Set.range (fun p : Fin (Module.finrank ℂ A)×Fin (Module.finrank ℂ R)=>
      D (a p.1) (b p.2)))=S
    exact (gramSpan_top_eq_basis_rectangle_span D a b).symm
  have gd : CrossGram (fun a b=>D a b) (fun a b=>Dp a b) := fun x z y w=>g x z y w
  have hSpan' : Submodule.span ℂ (Set.range (fun p : Fin (Module.finrank ℂ A)×Fin (Module.finrank ℂ R)=>
      Fp (a p.1) (b p.2)))=⊤ := by
    apply Submodule.map_injective_of_injective (f:=S'.subtype) S'.subtype_injective
    rw [Submodule.map_span,←Set.range_comp,Submodule.map_top,Submodule.range_subtype]
    change Submodule.span ℂ (Set.range (fun p : Fin (Module.finrank ℂ A)×Fin (Module.finrank ℂ R)=>
      Dp (a p.1) (b p.2)))=S'
    exact (actual_primed_span_eq_basis_rectangle D Dp gd a b).symm
  have HH := actual_three_by_n_primitive_core_primed_rank_le F Fp G hA hShape hFA hFB hTwo a b hSpan hSpan'
  have hEq := actual_partial_matrix_rank_eq_primed_span F Fp G a b
  rw [actual_primed_span_eq_basis_rectangle F Fp G a b,hSpan',finrank_top] at hEq
  rw [hEq] at HH
  exact HH

theorem actual_inner_rank_comparison_with_true_peeling
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1)
    (hA : Module.finrank ℂ A=3) (hU : Module.finrank ℂ U=2) :
    Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) ⊤)≤
      Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) U) := by
  obtain ⟨P⟩ := actual_pure_second_peeling_packet_exists C (fun a b=>Cp a b) g
  by_cases hTwo : Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' P.retained).comp C))≤2
  · have H := actual_inner_peeled_first_rank_le_two_preserves_primed_span C P U Cp g hOld (by omega) hTwo
    rw [H]
  · have H := actual_inner_retained_three_primed_upper C P U Cp g hOld hFull hRank hA (by omega)
    exact actual_inner_peel_three_comparison_of_retained_upper C P U Cp g hOld hFull hRank hU H

end
end PPTRank

#print axioms PPTRank.actual_inner_rank_comparison_with_true_peeling
