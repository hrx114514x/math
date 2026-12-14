import Suite.RankV10NormalEigenbasis
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace
open Matrix Module.End
set_option maxHeartbeats 2800000
/-- Joint eigenspaces of commuting self-adjoint maps span the whole
space: otherwise their orthogonal complement is a nonzero invariant
space and carries another actual common eigenvector. -/
private theorem commuting_gram_symmetric_joint_spans
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ι → E →ₗ[ℂ] E) (symm : ∀ i, (T i).IsSymmetric)
    (comm : ∀ i j, Commute (T i) (T j)) :
    (⨆ a : ι → ℂ, ⨅ j, eigenspace (T j) (a j)) = ⊤ := by
  classical
  let V (a : ι → ℂ) := ⨅ j, eigenspace (T j) (a j)
  let W : Submodule ℂ E := ⨆ a, V a
  have hinv (i : ι) (x : E) (hx : x ∈ W) : T i x ∈ W := by
    have hle : W ≤ W.comap (T i) := by
      apply iSup_le
      intro a x hx
      change T i x ∈ W
      have hv : x ∈ eigenspace (T i) (a i) := ((Submodule.mem_iInf _).mp hx) i
      rw [mem_eigenspace_iff.mp hv]
      exact W.smul_mem _ ((le_iSup V a) hx)
    exact hle hx
  have hperp (i : ι) (x : E) (hx : x ∈ Wᗮ) : T i x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [← symm i y x]
    exact hx _ (hinv _ _ hy)
  change W = ⊤
  apply Classical.byContradiction
  intro hW
  have hp : Wᗮ ≠ ⊥ := fun hp => hW (Submodule.orthogonal_eq_bot_iff.mp hp)
  letI : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hp
  let S (i : ι) := (T i).restrict (hperp i)
  have hc (i j : ι) : Commute (S i) (S j) := by
    change S i * S j = S j * S i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (comm i j).eq (x : E)
  obtain ⟨x,hx,hxE⟩ := exists_joint_eigenvector_commuting S hc
  choose a ha using hxE
  have hxV : (x:E) ∈ V a := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    exact mem_eigenspace_iff.mpr (congrArg Subtype.val (ha i))
  have hxW : (x:E) ∈ W := (le_iSup V a) hxV
  have hz := (Submodule.mem_orthogonal W (x:E)).mp x.2 _ hxW
  exact hx (Subtype.ext ((@inner_self_eq_zero ℂ _ _ _ _).mp hz))

private theorem orthogonal_of_gram_joint_symmetric_eigenspaces
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ι → E →ₗ[ℂ] E) (hT : ∀ i, (T i).IsSymmetric) :
    OrthogonalFamily ℂ (fun a : ι → ℂ => (⨅ j, eigenspace (T j) (a j) : Submodule ℂ E))
      (fun a => (⨅ j, eigenspace (T j) (a j) : Submodule ℂ E).subtypeₗᵢ) := by
  intro f g hfg Ef Eg
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hfg
  have H := LinearMap.IsSymmetric.orthogonalFamily_eigenspaces (hT a) ha
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Subtype.forall] at H
  apply H
  · exact (Submodule.mem_iInf <| fun _ ↦ eigenspace (T _) (f _)).mp Ef.2 _
  · exact (Submodule.mem_iInf <| fun _ ↦ eigenspace (T _) (g _)).mp Eg.2 _


theorem commuting_symmetric_has_joint_orthonormal_basis
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ι → E →ₗ[ℂ] E) (hT : ∀ i, (T i).IsSymmetric)
    (hTc : ∀ i j, Commute (T i) (T j)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i j, ∃ m : ℂ, T i (b j)=m • b j := by
  classical
  let V (a : ι → ℂ) := ⨅ j, eigenspace (T j) (a j)
  let I := {a // V a ≠ ⊥}
  have hOr := (orthogonal_of_gram_joint_symmetric_eigenspaces T hT).comp
    (show Function.Injective (Subtype.val : I → ι → ℂ) from Subtype.val_injective)
  have hchoose (i : I) : ∃ v : E, v ∈ V i.1 ∧ v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot i.2
  choose e he hne using hchoose
  have horth : Pairwise (fun i j : I => ⟪e i,e j⟫_ℂ = 0) := by
    intro i j hij
    exact hOr hij ⟨e i,he i⟩ ⟨e j,he j⟩
  have hlin : LinearIndependent ℂ e := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  letI : Finite I := hlin.finite
  letI : Fintype I := Fintype.ofFinite I
  have hAll : (⨆ a : ι → ℂ, V a) = ⊤ := commuting_gram_symmetric_joint_spans T hT hTc
  have hTop : (⨆ i : I, V i.1) = ⊤ := by
    rw [← hAll]
    apply le_antisymm (iSup_le fun i : I => le_iSup V i.1)
    apply iSup_le
    intro a
    by_cases h : V a = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup (fun i : I => V i.1) ⟨a,h⟩
  have hDi : DirectSum.IsInternal (fun a : I => V a.1) :=
    hOr.isInternal_iff.mpr (by rw [hTop,Submodule.top_orthogonal_eq_bot])
  let b := hDi.subordinateOrthonormalBasis rfl hOr
  let chi (i : Fin (Module.finrank ℂ E)) := (hDi.subordinateOrthonormalBasisIndex rfl i hOr).1
  exact ⟨b,fun i j =>
    ⟨chi j i,mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp
      (show b j ∈ V (chi j) from hDi.subordinateOrthonormalBasis_subordinate rfl j hOr)) i)⟩⟩

/-- Finite commuting actual orthogonal projections admit the literal
coordinate subspaces required by the saturated-axis argument. -/
theorem commuting_gram_projections_have_simultaneous_coordinate_subspaces
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : ι → Submodule ℂ E)
    (hP : ∀ i j (v : E), ((L i).orthogonalProjection ((L j).orthogonalProjection v : E) : E) =
      ((L j).orthogonalProjection ((L i).orthogonalProjection v : E) : E)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i, L i = Submodule.span ℂ (b '' {j | b j ∈ L i}) := by
  classical
  let P (i : ι) : E →ₗ[ℂ] E := (L i).subtype.comp (L i).orthogonalProjection.toLinearMap
  have sym (i : ι) : (P i).IsSymmetric := (L i).orthogonalProjection_isSymmetric
  have comm (i j : ι) : Commute (P i) (P j) := by
    apply LinearMap.ext
    intro v
    exact hP i j v
  obtain ⟨b,hb⟩ := commuting_symmetric_has_joint_orthonormal_basis P sym comm
  have hv (i : ι) (j : Fin (Module.finrank ℂ E)) : P i (b j)=0 ∨ b j ∈ L i := by
    obtain ⟨l,hl⟩ := hb i j
    by_cases hz : l=0
    · exact Or.inl (by rw [hl,hz,zero_smul])
    · have hh : l • b j ∈ L i := hl ▸ ((L i).orthogonalProjection (b j)).2
      exact Or.inr ((Submodule.smul_mem_iff _ hz).mp hh)
  refine ⟨b,fun i => le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact hj))⟩
  intro x hx
  let S := Submodule.span ℂ (b '' {j | b j ∈ L i})
  have X : P i x=x := (show ((L i).orthogonalProjection x:E)=x ↔ x∈L i from
    Submodule.orthogonalProjection_eq_self_iff).mpr hx
  have H := congrArg (P i) (b.toBasis.sum_repr x)
  rw [map_sum,X] at H
  rw [←H]
  apply S.sum_mem
  intro j hj
  rw [map_smul]
  apply S.smul_mem
  change P i (b j) ∈ S
  rcases hv i j with hh|hh
  · rw [hh]
    exact S.zero_mem
  · have h : P i (b j)=b j := (show ((L i).orthogonalProjection (b j):E)=b j ↔ b j∈L i from
      Submodule.orthogonalProjection_eq_self_iff).mpr hh
    rw [h]
    exact Submodule.subset_span ⟨j,hh,rfl⟩
#print axioms commuting_symmetric_has_joint_orthonormal_basis
#print axioms commuting_gram_projections_have_simultaneous_coordinate_subspaces
end PPTRank
