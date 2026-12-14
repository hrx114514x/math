import Suite.RankV10EffectiveOldTwoInnerProjection
import Suite.RankV10ActualInnerDifferencePSD

namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder BigOperators
set_option maxHeartbeats 4300000

section
variable {A B E E' : Type 0}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- The old primed inner Gram span, on the actual old first and
inner second subspaces. -/
def actualOldInnerPrimedSpan (Cp : A→B→ₗ[ℂ] E')
    (U : Submodule ℂ A) (Q : Submodule ℂ B) : Submodule ℂ E' :=
  Submodule.span ℂ {x | ∃ a ∈ U, ∃ b ∈ Q, x=Cp a b}

private theorem oldProjection_inner_right
    (S : Submodule ℂ E) (x y : E) (hx : x∈S) :
    ⟪x,S.orthogonalProjectionFn y⟫_ℂ=⟪x,y⟫_ℂ := by
  have H := (Submodule.mem_orthogonal S _).mp (S.sub_orthogonalProjection_mem_orthogonal y) x hx
  change ⟪x,y-S.orthogonalProjectionFn y⟫_ℂ=0 at H
  rw [inner_sub_right] at H
  exact (sub_eq_zero.mp H).symm

/-- For the actual old first restriction U and actual inner second
space Q, the whole-old projections have equal norm on Q once the
external groups remove all of their projection components. -/
theorem actual_old_inner_two_forces_whole_projection_norm_eq
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (h : A)
    (hDim : Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' Q).comp (C.comp U.subtype)))=2)
    (hR : Module.finrank ℂ (gramSpan C U Q)=Module.finrank ℂ Q+1)
    (hFull : ∀ q : Q,(∀ u : U,C u q=0)→q=0)
    (projIn : ∀ q : Q,(gramSpan C U ⊤).orthogonalProjectionFn (C h q)∈gramSpan C U Q)
    (projInP : ∀ q : Q,(primedOldSpan (fun a b=>Cp a b) U).orthogonalProjectionFn (Cp h q)∈
      actualOldInnerPrimedSpan Cp U Q)
    (pos : ∀ q : Q,0≤‖(gramSpan C U ⊤).orthogonalProjection (C h q)‖^2-
      ‖(primedOldSpan (fun a b=>Cp a b) U).orthogonalProjection (Cp h q)‖^2) :
    ∀ q : Q,‖(gramSpan C U ⊤).orthogonalProjection (C h q)‖^2=
      ‖(primedOldSpan (fun a b=>Cp a b) U).orthogonalProjection (Cp h q)‖^2 := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b=>Cp a b) U
  let R := gramSpan C U Q
  let Rp := actualOldInnerPrimedSpan Cp U Q
  let C₀ := (LinearMap.domRestrict' Q).comp (C.comp U.subtype)
  let Cp₀ (a : U) := (LinearMap.domRestrict' Q) (Cp a)
  have memR (a : U) (b : Q) : C₀ a b∈R :=
    Submodule.subset_span ⟨a,a.property,b,b.property,rfl⟩
  have memRp (a : U) (b : Q) : Cp₀ a b∈Rp :=
    Submodule.subset_span ⟨a,a.property,b,b.property,rfl⟩
  let F : U→ₗ[ℂ] Q→ₗ[ℂ] R :=
    {toFun := fun a=>(C₀ a).codRestrict R (memR a)
     map_add' := by intro x y; ext b; exact DFunLike.congr_fun (map_add C₀ x y) b
     map_smul' := by intro t x; ext b; exact DFunLike.congr_fun (map_smul C₀ t x) b}
  let Fp (a : U) := (Cp₀ a).codRestrict Rp (memRp a)
  let pad : (Q→ₗ[ℂ] R)→ₗ[ℂ](Q→ₗ[ℂ] E) :=
    {toFun := fun s=>R.subtype.comp s
     map_add' := by intro x y; ext b; simp
     map_smul' := by intro t x; ext b; simp}
  have padi : Function.Injective pad := by
    intro p q he
    ext x
    exact DFunLike.congr_fun he x
  have hPad : pad.comp F=C₀ := rfl
  have hFr := (Submodule.equivMapOfInjective pad padi (LinearMap.range F)).finrank_eq
  rw [←LinearMap.range_comp,hPad] at hFr
  have dimF : Module.finrank ℂ (LinearMap.range F)=2 := hFr.trans hDim
  let P := S.subtype.comp S.orthogonalProjection.toLinearMap
  let Pp := Sp.subtype.comp Sp.orthogonalProjection.toLinearMap
  let D := ((P.comp (C h)).domRestrict Q).codRestrict R projIn
  let Dp := ((Pp.comp (Cp h)).domRestrict Q).codRestrict Rp projInP
  have hD (b : Q) : (D b:E)=S.orthogonalProjectionFn (C h b) := rfl
  have hDp (b : Q) : (Dp b:E')=Sp.orthogonalProjectionFn (Cp h b) := rfl
  have hF (a : U) (b : Q) : (F a b:E)=C a b := rfl
  have hFp (a : U) (b : Q) : (Fp a b:E')=Cp a b := rfl
  have G : CrossGram (fun a b=>F a b) (fun a b=>Fp a b) := fun a z b t=>g a z b t
  have eS (a : U) (b : Q) : C a b∈S :=
    Submodule.subset_span ⟨a,a.property,b,Submodule.mem_top,rfl⟩
  have eSp (a : U) (b : Q) : Cp a b∈Sp :=
    Submodule.subset_span ⟨a,a.property,b,rfl⟩
  have mix (a : U) (b t : Q) : ⟪Fp a b,Dp t⟫_ℂ=⟪D b,F a t⟫_ℂ := by
    rw [Submodule.coe_inner,Submodule.coe_inner,hFp,hDp,hD,hF,oldProjection_inner_right Sp _ _ (eSp a b)]
    rw [g (a: A) h (b:B) (t:B),←inner_conj_symm (S.orthogonalProjectionFn (C h b)),
      oldProjection_inner_right S _ _ (eS a t),inner_conj_symm]
  have hs : gramSpan F ⊤ ⊤=⊤ := by
    apply Submodule.map_injective_of_injective (f:=R.subtype) R.subtype_injective
    unfold gramSpan
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
    change Submodule.span ℂ _=Submodule.span ℂ _
    congr 1
    ext z
    constructor
    · rintro ⟨v,⟨a,_,b,_,rfl⟩,rfl⟩
      exact ⟨a,a.property,b,b.property,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨F ⟨a,ha⟩ ⟨b,hb⟩,⟨⟨a,ha⟩,Submodule.mem_top,⟨b,hb⟩,Submodule.mem_top,rfl⟩,rfl⟩
  have hsp : primedOldSpan (fun a b=>Fp a b) (⊤ : Submodule ℂ U)=⊤ := by
    apply Submodule.map_injective_of_injective (f:=Rp.subtype) Rp.subtype_injective
    unfold primedOldSpan
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
    change Submodule.span ℂ _=Submodule.span ℂ _
    congr 1
    ext z
    constructor
    · rintro ⟨v,⟨a,_,b,rfl⟩,rfl⟩
      exact ⟨a,a.property,b,b.property,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨Fp ⟨a,ha⟩ ⟨b,hb⟩,⟨⟨a,ha⟩,Submodule.mem_top,⟨b,hb⟩,rfl⟩,rfl⟩
  have fullF (b : Q) (hb : ∀ a,F a b=0) : b=0 :=
    hFull b (fun a=>congrArg Subtype.val (hb a))
  let b := Module.finBasis ℂ Q
  have hpos : (actualGramMatrix (fun j=>D (b j))-actualGramMatrix (fun j=>Dp (b j))).PosSemidef := by
    have H := actual_inner_gram_difference_is_PSD (⊤ : Submodule ℂ Q)
      (fun j => ⟨b j,Submodule.mem_top⟩) D Dp (by
        intro z _
        exact pos z)
    exact H
  have H := actual_inner_projection_norm_eq_of_effective_old_two F Fp G D Dp mix dimF hR hs hsp fullF b hpos
  exact H

end
end PPTRank

#print axioms PPTRank.actual_old_inner_two_forces_whole_projection_norm_eq
