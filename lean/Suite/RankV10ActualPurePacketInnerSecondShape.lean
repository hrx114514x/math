import Suite.RankV10ActualFintypeSumSubsingleton
import Suite.RankV10ActualPureSecondPeelingPacket
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2600000

noncomputable def actualPureInnerSecondEmbedding
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype)) (f : U→ₗ[ℂ] T) :
    let L := {i : P.index // P.func i∈(LinearMap.ker f).dualAnnihilator}
    P.retained×(L→ℂ)→ₗ[ℂ] B := by
  classical
  intro L
  exact (P.retained.subtype.comp (LinearMap.fst ℂ _ _))+
    ((∑ i : L,(LinearMap.proj i).smulRight (P.column i.1)).comp (LinearMap.snd ℂ _ _))

theorem actual_pure_inner_second_embedding_readout
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype)) (f : U→ₗ[ℂ] T) :
    let L := {i : P.index // P.func i∈(LinearMap.ker f).dualAnnihilator}
    letI := Classical.decPred (fun i : P.index => P.func i∈(LinearMap.ker f).dualAnnihilator)
    let J := actualPureInnerSecondEmbedding C U P f
    (∀ z,J z=(z.1:B)+∑ i : L,z.2 i • P.column i.1) ∧
    (∀ z,P.project (J z)=z.1) ∧
    (∀ z (i : L),P.coord i.1 (J z)=z.2 i) ∧ Function.Injective J := by
  classical
  intro L J
  have eq (z : P.retained×(L→ℂ)) : J z=(z.1:B)+∑ i : L,z.2 i • P.column i.1 := by
    simp [J,actualPureInnerSecondEmbedding,LinearMap.sum_apply,LinearMap.smulRight_apply]
    congr 1
  have hpr (z : P.retained×(L→ℂ)) : P.project (J z)=z.1 := by
    rw [eq]
    simp [P.project_id,P.project_column]
  have hco (z : P.retained×(L→ℂ)) (i : L) : P.coord i.1 (J z)=z.2 i := by
    rw [eq,map_add,P.coord_retained,zero_add,map_sum]
    simp only [map_smul,smul_eq_mul,P.coord_column]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      have H : i.1≠j.1 := fun Z=>h (Subtype.ext Z.symm)
      simp [H]
    · simp
  refine ⟨eq,hpr,hco,?_⟩
  intro x y H
  exact Prod.ext (by rw [←hpr x,←hpr y,H]) (funext (fun i=>by rw [←hco x i,←hco y i,H]))

theorem actual_pure_inner_second_core_factor_on_kernel
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype)) (f : U→ₗ[ℂ] T)
    (core : ∀ u : U,f u=0→∀ b : P.retained,C u b=0) :
    ∀ (u : U),f u=0→∀ z,C u (actualPureInnerSecondEmbedding C U P f z)=0 := by
  classical
  obtain ⟨eq,_,_,_⟩ := actual_pure_inner_second_embedding_readout C U P f
  intro u hu z
  rw [eq,map_add,map_sum,core u hu,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hz := (Submodule.mem_dualAnnihilator (P.func i.1)).mp i.2 u (LinearMap.mem_ker.mpr hu)
  rw [map_smul,show C u (P.column i.1)=P.func i.1 u • P.gram i.1 from P.actual_pure u i.1,
    hz,zero_smul,smul_zero]

#print axioms actual_pure_inner_second_embedding_readout
#print axioms actual_pure_inner_second_core_factor_on_kernel
end PPTRank
