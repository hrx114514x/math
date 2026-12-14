import Suite.RankV10ActualRankNSuccOneSidedRigidity
namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators Classical
set_option maxHeartbeats 4400000
/-- The old Gram output space is its literal span in the ambient
extension. Projecting the new column gives exactly the mixed crossed
relation consumed by the verified one-sided rigidity theorem. -/
theorem actual_one_sided_extension_projected_pairing
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (O : Submodule ℂ A) (Q : Submodule ℂ B) (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (hS : ∀ (a : O) (b : Q), C a b∈S) (hSp : ∀ (a : O) (b : Q), Cp a b∈Sp)
    (h : A) :
    ∃ (C₀ : O→ₗ[ℂ] Q→ₗ[ℂ] S) (Cp₀ : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp)
      (D : Q→ₗ[ℂ] S) (Dp : Q→ₗ[ℂ] Sp),
      CrossGram (fun a b => C₀ a b) (fun a b => Cp₀ a b) ∧
      (∀ (a : O) (b : Q),(C₀ a b:E)=C a b ∧ (Cp₀ a b:E')=Cp a b) ∧
      (∀ b : Q, D b=S.orthogonalProjection (C h b) ∧ Dp b=Sp.orthogonalProjection (Cp h b)) ∧
      (∀ (v w : Q) (a : O), ⟪D v,C₀ a w⟫_ℂ=⟪Cp₀ a v,Dp w⟫_ℂ) := by
  let C₀ : O→ₗ[ℂ] Q→ₗ[ℂ] S := {
    toFun := fun a => ((C a).comp Q.subtype).codRestrict S (hS a)
    map_add' := by
      intro a b; ext x
      exact congrArg (fun F : B→ₗ[ℂ] E => F x) (map_add C (a:A) (b:A))
    map_smul' := by
      intro z a; ext x
      exact congrArg (fun F : B→ₗ[ℂ] E => F x) (map_smul C z (a:A)) }
  let Cp₀ : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp := {
    toFun := fun a => ((Cp a).comp Q.subtype).codRestrict Sp (hSp a)
    map_add' := by
      intro a b; ext x
      exact congrArg (fun F : B→ₗ[ℂ] E' => F x) (map_add Cp (a:A) (b:A))
    map_smul' := by
      intro z a; ext x
      exact congrArg (fun F : B→ₗ[ℂ] E' => F x) (map_smulₛₗ Cp z (a:A)) }
  let D := S.orthogonalProjection.toLinearMap.comp ((C h).comp Q.subtype)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp ((Cp h).comp Q.subtype)
  refine ⟨C₀,Cp₀,D,Dp,fun a b v w => ?_,fun a b => ⟨rfl,rfl⟩,fun b => ⟨rfl,rfl⟩,?_⟩
  · exact g a b v w
  · intro v w a
    change ⟪(S.orthogonalProjection (C h v):E),C a w⟫_ℂ=
      ⟪Cp a v,(Sp.orthogonalProjection (Cp h w):E')⟫_ℂ
    have hu := S.orthogonalProjection_inner_eq_zero (C h v) (C a w) (hS a w)
    rw [inner_sub_left,sub_eq_zero] at hu
    have hp := (Submodule.mem_orthogonal Sp _).mp
      (Submodule.sub_orthogonalProjection_mem_orthogonal (Cp h w)) (Cp a v) (hSp a v)
    change ⟪Cp a v,Cp h w-(Sp.orthogonalProjection (Cp h w):E')⟫_ℂ=0 at hp
    rw [inner_sub_right,sub_eq_zero] at hp
    exact hu.symm.trans ((g a h v w).symm.trans hp)
#print axioms actual_one_sided_extension_projected_pairing
end PPTRank
