import Suite.RankV10ActualPureSecondPeelingPacket
import Suite.RankV10InnerSameFirstRankComparison

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

section
variable {A B E E' : Type}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

theorem actual_inner_peel_each_line_survives
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (hOld : gramSpan C U ⊤ = gramSpan C ⊤ ⊤) :
    ∀ i : P.index, ∃ a : U, P.func i a ≠ 0 := by
  classical
  intro i
  by_contra! H
  have test (a : A) (ha : a ∈ U) (b : B) : ⟪P.gram i,C a b⟫_ℂ=0 := by
    rw [P.actual_expansion a b,inner_add_right,P.retained_orthogonal,zero_add,inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [P.actual_pure,inner_smul_right,inner_smul_right]
    by_cases e : i=j
    · subst j
      rw [H ⟨a,ha⟩,zero_mul,mul_zero]
    · rw [P.gram_orthogonal i j e,mul_zero,mul_zero]
  have testSpan (z : E) (hz : z ∈ gramSpan C U ⊤) : ⟪P.gram i,z⟫_ℂ=0 := by
    unfold gramSpan at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,b,_,rfl⟩ := hx
      exact test a ha b
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_right,ihx,ihy]
    | smul c x hx ih => simp [inner_smul_right,ih]
  obtain ⟨a,ha⟩ : ∃ a, P.func i a≠0 := by
    by_contra! H
    apply P.func_ne_zero i
    ext x
    exact H x
  have hv : P.gram i ∈ gramSpan C U ⊤ := by
    rw [hOld]
    have h : C a (P.column i) ∈ gramSpan C ⊤ ⊤ :=
      Submodule.subset_span ⟨a,Submodule.mem_top,(P.column i),Submodule.mem_top,rfl⟩
    rw [P.actual_pure] at h
    simpa [smul_smul,ha] using
      (gramSpan C ⊤ ⊤).smul_mem ((P.func i a)⁻¹) h
  have hh := (@inner_self_eq_zero ℂ _ _ _ _).mp (testSpan _ hv)
  simpa [hh] using P.unit_gram i

theorem actual_inner_peel_primed_line_in_old
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤) :
    ∀ a (i : P.index), Cp a (P.column i) ∈ primedOldSpan (fun a b=>Cp a b) U := by
  intro a i
  obtain ⟨u,hu⟩ := actual_inner_peel_each_line_survives C P U hOld i
  let t := P.func i a / P.func i u
  have ht : t * P.func i u=P.func i a := div_mul_cancel₀ _ hu
  have hzero : C (a-t • (u:A)) (P.column i)=0 := by
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,P.actual_pure,P.actual_pure,
      smul_smul,ht,sub_self]
  obtain ⟨hsub,hsmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b=>Cp a b) g
  have H := (paired_zeros g (a-t • (u:A)) (P.column i)).mp hzero
  rw [hsub,hsmul,sub_eq_zero] at H
  rw [H]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨u,u.property,P.column i,rfl⟩

theorem actual_inner_primed_peel_expansion
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b)) :
    ∀ a b,Cp a b=Cp a (P.project b)+∑ i,P.coord i b • Cp a (P.column i) := by
  classical
  intro a b
  let v : B := (P.project b:B)+∑ i,P.coord i b • P.column i
  have hzero : C a (b-v)=0 := by
    rw [map_sub,sub_eq_zero]
    dsimp only [v]
    rw [map_add,map_sum]
    simp only [map_smul]
    exact P.actual_expansion a b
  have H := (paired_zeros g a (b-v)).mp hzero
  rw [map_sub,sub_eq_zero] at H
  rw [H]
  simp [v,map_smul]

theorem actual_inner_peel_two_first_preserves_primed_span
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hSame : Module.finrank ℂ (LinearMap.range (((LinearMap.domRestrict' P.retained).comp C).comp U.subtype)) =
      Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' P.retained).comp C))) :
    primedOldSpan (fun a b=>Cp a b) U=primedOldSpan (fun a b=>Cp a b) ⊤ := by
  classical
  let D := (LinearMap.domRestrict' P.retained).comp C
  let Dp (a : A) (b : P.retained) := Cp a b
  have gD : CrossGram (fun a b=>D a b) Dp := fun a a' b b'=>g a a' b b'
  have hr := same_actual_first_support_preserves_primed_gram_span D Dp gD U hSame
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨a,ha,b,rfl⟩
    exact ⟨a,Submodule.mem_top,b,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨a,ha,b,rfl⟩
    change Cp a b ∈ primedOldSpan (fun a b=>Cp a b) U
    rw [actual_inner_primed_peel_expansion C P Cp g a b]
    apply Submodule.add_mem
    · have hb : Dp a (P.project b) ∈ primedOldSpan Dp U := by
        rw [hr]
        exact Submodule.subset_span ⟨a,Submodule.mem_top,P.project b,rfl⟩
      have hm : primedOldSpan Dp U ≤ primedOldSpan (fun a b=>Cp a b) U := by
        apply Submodule.span_mono
        rintro x ⟨z,hz,v,rfl⟩
        exact ⟨z,hz,(v:B),rfl⟩
      exact hm hb
    · apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      exact actual_inner_peel_primed_line_in_old C P U Cp g hOld a i

end
end PPTRank

#print axioms PPTRank.actual_inner_peel_each_line_survives
#print axioms PPTRank.actual_inner_peel_two_first_preserves_primed_span
