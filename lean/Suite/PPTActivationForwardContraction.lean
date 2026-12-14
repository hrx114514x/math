import Suite.PPTActivationSteering
import Suite.PPTV15TensorExpect
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductVec)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def BobContract {n : ℕ} (b : B→ℂ) (y : (Fin (n+1)→B)→ℂ) : (Fin n→B)→ℂ :=
  fun w=> ∑ j : B,star (b j)*y (Fin.cons j w)

def BobActive [DecidableEq I] {n : ℕ} (b : I→B→ℂ) (y : (Fin (n+1)→B)→ℂ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>BobContract (b i) y≠0)

theorem bob_active_iff [DecidableEq I] {n : ℕ}
    (b : I→B→ℂ) (y : (Fin (n+1)→B)→ℂ) (i : I) :
    i∈BobActive b y↔BobContract (b i) y≠0 := by
  simp [BobActive]

def ProductListUnextendible (a : I→A→ℂ) (b : I→B→ℂ) : Prop :=
  ∀ x : A→ℂ,∀ y : B→ℂ,x≠0→y≠0→
    ∃ i, star (a i) ⬝ᵥ x≠0 ∧ star (b i) ⬝ᵥ y≠0

theorem bob_active_has_no_common_annihilator [DecidableEq I] {n : ℕ}
    (a : I→A→ℂ) (b : I→B→ℂ) (un : ProductListUnextendible a b)
    (y : (Fin (n+1)→B)→ℂ) (yn : y≠0) (x : A→ℂ) (xn : x≠0) :
    ∃ i∈BobActive b y,star (a i) ⬝ᵥ x≠0 := by
  let Z (j : B) (w : Fin n→B) := y (Fin.cons j w)
  have hZ : Z≠0 := by
    intro e
    apply yn
    funext w
    have h := congrFun (congrFun e (w 0)) (Fin.tail w)
    simpa only [Z,Fin.cons_self_tail,Pi.zero_apply] using h
  obtain ⟨i,hi,nz⟩ := PPTActivationSteering.contraction_active a b un Z hZ x xn
  exact ⟨i,(bob_active_iff b y i).2 nz,hi⟩

theorem bob_tensor_word_contraction {n : ℕ}
    (b : I→B→ℂ) (w : Fin (n+1)→I) (y : (Fin (n+1)→B)→ℂ) :
    star (tensorProductVec (fun r=>b (w r))) ⬝ᵥ y =
      star (tensorProductVec (fun r=>b (Fin.tail w r))) ⬝ᵥ BobContract (b (w 0)) y := by
  let e : B×(Fin n→B) ≃ (Fin (n+1)→B) := Fin.consEquiv (fun _ : Fin (n+1)=>B)
  let F (u : Fin (n+1)→B) := star (tensorProductVec (fun r=>b (w r)) u)*y u
  change (∑ v,F v)=_
  rw [←Equiv.sum_comp e F,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [F,e,Fin.consEquiv_apply,tensorProductVec,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    star_mul',Pi.star_apply,dotProduct,BobContract,Finset.mul_sum,Fin.tail]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  change _ * y (Fin.cons w j) = _
  ring

#print axioms bob_active_has_no_common_annihilator
#print axioms bob_tensor_word_contraction
end
end PPTActivationForward
