import Suite.RankV10ActualInnerPeelFirstSupport

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 3000000

section
variable {A B E E' : Type}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- On both the genuine old and enlarged primed spaces, the removed
summands have one and the same span, with dimension exactly the number
of removed pure directions. The retained Gram family is orthogonal
to that span. In particular the difference of primed ranks survives
the peel literally, rather than merely being bounded. -/
theorem actual_inner_primed_peel_exact_common_rank
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤) :
    ∀ W : Submodule ℂ A, U≤W →
      Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) W)=
        Module.finrank ℂ (primedOldSpan (fun a (b : P.retained)=>Cp a b) W)+Fintype.card P.index := by
  classical
  choose u hu using actual_inner_peel_each_line_survives C P U hOld
  let v (i : P.index) := Cp (u i) (P.column i)
  let S := Submodule.span ℂ (Set.range v)
  have hN (i : P.index) : v i≠0 := by
    intro he
    have H := (paired_zeros g (u i) (P.column i)).mpr he
    rw [P.actual_pure] at H
    have hG : P.gram i≠0 := by
      intro H
      simpa [H] using P.unit_gram i
    exact (smul_ne_zero (hu i) hG) H
  have hOrth (i j : P.index) (h : i≠j) : ⟪v i,v j⟫_ℂ=0 := by
    change ⟪Cp (u i) (P.column i),Cp (u j) (P.column j)⟫_ℂ=0
    rw [g]
    change ⟪C (u j) (P.column i),C (u i) (P.column j)⟫_ℂ=0
    rw [P.actual_pure,P.actual_pure,inner_smul_left,inner_smul_right,
      P.gram_orthogonal i j h,mul_zero,mul_zero]
  have hS : Module.finrank ℂ S = Fintype.card P.index :=
    finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hN hOrth)
  have hPure (a : A) (i : P.index) : Cp a (P.column i) ∈ S := by
    let t := P.func i a/P.func i (u i)
    have ht : t*P.func i (u i)=P.func i a := div_mul_cancel₀ _ (hu i)
    have H : C (a-t • (u i:A)) (P.column i)=0 := by
      rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
        P.actual_pure,P.actual_pure,smul_smul,ht,sub_self]
    obtain ⟨hsub,hsmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b=>Cp a b) g
    have H' := (paired_zeros g (a-t • (u i:A)) (P.column i)).mp H
    rw [hsub,hsmul,sub_eq_zero] at H'
    rw [H']
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  intro W hW
  let R := primedOldSpan (fun a (b : P.retained)=>Cp a b) W
  let Q := primedOldSpan (fun a b=>Cp a b) W
  have hR : R≤Q := by
    apply Submodule.span_mono
    rintro z ⟨a,ha,b,rfl⟩
    exact ⟨a,ha,(b:B),rfl⟩
  have hSQ : S≤Q := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact Submodule.subset_span ⟨u i,hW (u i).property,P.column i,rfl⟩
  have hQS : Q=R⊔S := by
    refine le_antisymm ?_ (sup_le hR hSQ)
    apply Submodule.span_le.mpr
    rintro x ⟨a,ha,b,rfl⟩
    change Cp a b ∈ R⊔S
    rw [actual_inner_primed_peel_expansion C P Cp g a b]
    apply Submodule.add_mem
    · exact (show R≤R⊔S from le_sup_left) (Submodule.subset_span ⟨a,ha,P.project b,rfl⟩)
    · apply Submodule.sum_mem
      intro i _
      exact (show S≤R⊔S from le_sup_right) (S.smul_mem _ (hPure a i))
  have hOrthRS : S≤Rᗮ := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    apply (Submodule.mem_orthogonal R (v i)).2
    intro z hz
    unfold R primedOldSpan at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,ha,b,rfl⟩ := hz
      change ⟪Cp a b,Cp (u i) (P.column i)⟫_ℂ=0
      rw [g]
      change ⟪C (u i) b,C a (P.column i)⟫_ℂ=0
      rw [P.actual_pure,inner_smul_right]
      have H : ⟪C (u i) b,P.gram i⟫_ℂ=0 := by
        rw [←inner_conj_symm,P.retained_orthogonal,map_zero]
      rw [H,mul_zero]
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_left,ihx,ihy]
    | smul c x hx ih => simp [inner_smul_left,ih]
  have hDis : Disjoint R S := Submodule.disjoint_def.mpr (fun x hx hS =>
    (@inner_self_eq_zero ℂ _ _ _ _).mp (((Submodule.mem_orthogonal R x).mp (hOrthRS hS)) x hx))
  have H := Submodule.finrank_sup_add_finrank_inf_eq R S
  rw [hDis.eq_bot,finrank_bot,add_zero,hS] at H
  change Module.finrank ℂ Q=_
  rw [hQS]
  exact H

end
end PPTRank

#print axioms PPTRank.actual_inner_primed_peel_exact_common_rank
