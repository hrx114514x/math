import Suite.RankV10ActualNormalizedExternalAssembly
namespace PPTRank
open scoped Matrix ComplexOrder InnerProductSpace BigOperators
set_option maxHeartbeats 4500000

/-- An actual old Gram span equals the span of its pure coordinate
axes, on each of the two crossed Gram sides. -/
theorem both_old_gram_spans_eq_normalized_pure_coordinate_spans
    {A B E E' I : Type} [Fintype I]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C₀ U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (u₀ : U) (hn : ∀ i, l i u₀ ≠ 0)
    (old : ∀ (u : U) i, C₀ u (e i)=l i u • v i) :
    gramSpan C₀ U ⊤ = Submodule.span ℂ (Set.range v) ∧
      primedOldSpan (fun a b => Cp a b) U =
        Submodule.span ℂ (Set.range (fun i => Cp u₀ ((l i u₀)⁻¹ • (e i:B)))) := by
  classical
  obtain ⟨cs,cm⟩ := primed_sub_and_conj_smul_of_crossgram C₀ (fun a b => Cp a b) g
  let V := zeroFiber C₀ U
  let P := Q.linearProjOfIsCompl V hQ
  let R := V.linearProjOfIsCompl Q hQ.symm
  let w (i : I) := Cp u₀ ((l i u₀)⁻¹ • (e i:B))
  have hsum (b : B) : (P b:B)+(R b:B)=b := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQ b
  have hgen (a : U) (b : B) : C₀ a (R b)=0 := mem_zeroFiber.mp (R b).2 a a.2
  have hgen' (a : U) (b : B) : Cp a (R b)=0 := (paired_zeros g a (R b)).mp (hgen a b)
  have hrowp (a : U) (i : I) : Cp a (e i)=
      (star (l i a / l i u₀) * l i u₀) • w i := by
    let c := l i a / l i u₀
    let z := a-c • u₀
    have hc : c*l i u₀=l i a := div_mul_cancel₀ _ (hn i)
    have hz : C₀ z (e i)=0 := by
      rw [old]
      change (l i (a-c • u₀)) • v i=0
      rw [map_sub,map_smul,smul_eq_mul,hc,sub_self,zero_smul]
    have hp := (paired_zeros g (z:A) (e i:B)).mp hz
    change Cp ((a:A)-c • (u₀:A)) (e i)=0 at hp
    rw [cs,cm,sub_eq_zero] at hp
    have hw : Cp u₀ (e i)=l i u₀ • w i := by
      change Cp u₀ (e i)=l i u₀ • Cp u₀ ((l i u₀)⁻¹ • (e i:B))
      rw [map_smul,smul_smul,mul_inv_cancel₀ (hn i),one_smul]
    rw [hp,hw,smul_smul]
  constructor
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,_,rfl⟩
      let u : U := ⟨a,ha⟩
      change C₀ u b ∈ _
      rw [←hsum b,map_add,hgen,add_zero]
      have hs := congrArg Subtype.val (e.sum_repr (P b))
      change ((∑ i, (e.repr (P b) i) • e i : Q) : B) = (P b:B) at hs
      rw [←hs]
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,old]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine Submodule.subset_span ⟨u₀,u₀.2,((l i u₀)⁻¹ • (e i:B)),Submodule.mem_top,?_⟩
      rw [map_smul,old,smul_smul,inv_mul_cancel₀ (hn i),one_smul]
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,rfl⟩
      let u : U := ⟨a,ha⟩
      change Cp u b ∈ Submodule.span ℂ (Set.range w)
      rw [←hsum b,map_add,hgen',add_zero]
      have hs := congrArg Subtype.val (e.sum_repr (P b))
      change ((∑ i, (e.repr (P b) i) • e i : Q) : B) = (P b:B) at hs
      rw [←hs]
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,hrowp]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨u₀,u₀.2,((l i u₀)⁻¹ • (e i:B)),rfl⟩

#print axioms both_old_gram_spans_eq_normalized_pure_coordinate_spans

/-- The full source old projections are represented by the actual
crossed matrices, with no substituted projection or weight premise.
This packages the verified pre-grouping external-block assembly. -/
theorem normalized_old_crossed_gram_actual_projection_commutator
    {A B E E' I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C₀ U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (hON : Orthonormal ℂ v) (hn : ∀ i, l i≠0)
    (old : ∀ (u : U) i, C₀ u (e i)=l i u • v i) :
    ∃ (u₀ : U) (w : I → E') (M : A →ₗ[ℂ] Matrix I I ℂ),
      (∀ i, l i u₀≠0) ∧ Orthonormal ℂ w ∧
      (∀ i j, (¬∃ c : ℂ, l i=c • l j) → ∀ a, M a i j=0) ∧
      (∀ a (x : I → ℂ),
        let y := ∑ j, x j • ((l j u₀)⁻¹ • (e j:B))
        ‖(gramSpan C₀ U ⊤).orthogonalProjection (C₀ a y)‖^2-
          ‖(primedOldSpan (fun a b => Cp a b) U).orthogonalProjection (Cp a y)‖^2 =
          (star x ⬝ᵥ (((M a)ᴴ*M a - M a*(M a)ᴴ) *ᵥ x)).re) := by
  obtain ⟨u₀,w,M,hnorm,hw,hbasis,hcoeff,hoff⟩ :=
    actual_old_pure_coordinates_normalized_crossed_matrices C₀ Cp g U Q e l v hON hn old
  obtain ⟨hS,hSp⟩ := both_old_gram_spans_eq_normalized_pure_coordinate_spans
    C₀ Cp g U Q hQ e l v u₀ hnorm old
  have hSp' : primedOldSpan (fun a b => Cp a b) U = Submodule.span ℂ (Set.range w) := by
    have heq : (fun i : I => Cp u₀ ((l i u₀)⁻¹ • (e i:B)))=w :=
      funext fun i => (hbasis i).2
    rw [hSp,heq]
  refine ⟨u₀,w,M,hnorm,hw,hoff,fun a x => ?_⟩
  dsimp only
  rw [hS,hSp']
  exact actual_old_coordinate_projection_norm_difference C₀ Cp v w hON hw
    (fun j => (l j u₀)⁻¹ • (e j:B)) (fun a => M a) hcoeff a x

#print axioms normalized_old_crossed_gram_actual_projection_commutator

end PPTRank
