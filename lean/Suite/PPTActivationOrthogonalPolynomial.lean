import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace PPTActivationOrthogonal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {D W F : Type} [DecidableEq D] [Field F]

def squarefreeEvaluation (samples : W→Finset D) (S : Finset D) : W→F :=
  fun w=>if S⊆samples w then 1 else 0

def squarefreeEvaluationSpan (samples : W→Finset D) (n : ℕ) : Submodule F (W→F) :=
  Submodule.span F (Set.range (fun S : {T : Finset D // T.card≤n} => squarefreeEvaluation samples S.val))

theorem monomial_member (samples : W→Finset D) (S : Finset D) {n : ℕ} (h : S.card≤n) :
    squarefreeEvaluation (F:=F) samples S∈squarefreeEvaluationSpan samples n :=
  Submodule.subset_span ⟨⟨S,h⟩,rfl⟩

theorem squarefreeEvaluation_mul_affine_span
    (samples : W→Finset D) (J : Finset D) (c : F) (n : ℕ)
    (g : W→F) (h : g∈squarefreeEvaluationSpan samples n) :
    (fun w => ((∑ i∈J,(if i∈samples w then 1 else 0 : F))-c)*g w)∈
      squarefreeEvaluationSpan samples (n+1) := by
  classical
  let S := squarefreeEvaluationSpan (F:=F) samples (n+1)
  let f : W→F := fun w=> (∑ i∈J, (if i∈samples w then 1 else 0 : F))-c
  let L : (W→F)→ₗ[F](W→F) :=
    { toFun := fun g w=>f w*g w
      map_add' := fun g h=>funext (fun w=>by simp [mul_add])
      map_smul' := fun a g=>funext (fun w=>by simp [mul_left_comm]) }
  change L g∈S
  have h' : g∈Submodule.span F
      (Set.range fun T : {T : Finset D // T.card≤n}=> squarefreeEvaluation (F:=F) samples T.val) := h
  refine Submodule.span_induction (p:=fun g _=>L g∈S) ?_ ?_ ?_ ?_ h'
  · rintro _ ⟨⟨T,hT⟩,rfl⟩
    have rep : L (squarefreeEvaluation samples T) =
        (∑ i∈J,squarefreeEvaluation (F:=F) samples (insert i T)) -
          c • squarefreeEvaluation samples T := by
      funext w
      simp only [L,LinearMap.coe_mk,AddHom.coe_mk,f,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,sub_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold squarefreeEvaluation
      by_cases hh : i∈samples w <;> by_cases ht : T⊆samples w <;>
        simp [hh,ht,Finset.insert_subset_iff]
    rw [rep]
    apply S.sub_mem
    · exact S.sum_mem (fun i _=>monomial_member samples _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT)))
    · exact S.smul_mem _ (monomial_member samples _ (hT.trans (Nat.le_succ _)))
  · change L 0∈S
    rw [map_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy
    change L (x+y)∈S
    rw [map_add]
    exact S.add_mem hx hy
  · intro a x _ hx
    change L (a•x)∈S
    rw [map_smul]
    exact S.smul_mem _ hx

theorem squarefreeEvaluation_product_affine_span {I : Type} [DecidableEq I]
    (samples : W→Finset D) (J : Finset D) (p : I→F) (S : Finset I) :
    (fun w => ∏ j∈S,((∑ i∈J,(if i∈samples w then 1 else 0 : F))-p j)) ∈
      squarefreeEvaluationSpan samples S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have E : (fun _ : W => (1:F))=squarefreeEvaluation samples ∅ := by
      funext w
      simp [squarefreeEvaluation]
    simp only [Finset.prod_empty,Finset.card_empty,E]
    exact monomial_member samples ∅ (by simp)
  | insert i S his ih =>
    simp only [Finset.prod_insert his,Finset.card_insert_of_not_mem his]
    exact squarefreeEvaluation_mul_affine_span samples J (p i) _ _ ih

#print axioms squarefreeEvaluation_product_affine_span
end
end PPTActivationOrthogonal
