import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {E R : Type} [DecidableEq E] [DecidableEq R] [Fintype E] [Fintype R]

theorem confined_columns_independent (a : E→R→ℝ) (S : Finset E) (W : Finset R)
    (hi : LinearIndependent ℝ a) (hzero : ∀ e∈S,∀ v∉W,a e v=0) :
    LinearIndependent ℝ (fun e : ↥S => fun v : ↥W => a e.val v.val) := by
  classical
  let L : (↥W→ℝ) →ₗ[ℝ] (R→ℝ) :=
    { toFun := fun x v => if h : v∈W then x ⟨v,h⟩ else 0
      map_add' := by intro x y; funext v; by_cases h : v∈W <;> simp [h]
      map_smul' := by intro c x; funext v; by_cases h : v∈W <;> simp [h] }
  apply LinearIndependent.of_comp L
  have H : (fun e : ↥S => L (fun v : ↥W => a e.val v.val))=(fun e : ↥S => a e.val) := by
    funext e v
    change (if h : v∈W then a e.val v else 0)=a e.val v
    by_cases h : v∈W
    · simp [h]
    · simp [h,hzero e.val e.property v h]
  change LinearIndependent ℝ (fun e : ↥S => L (fun v : ↥W => a e.val v.val))
  rw [H]
  exact hi.comp Subtype.val Subtype.val_injective

theorem confined_columns_card_le (a : E→R→ℝ) (S : Finset E) (W : Finset R)
    (hi : LinearIndependent ℝ a) (hzero : ∀ e∈S,∀ v∉W,a e v=0) :
    S.card≤W.card := by
  have H := (confined_columns_independent a S W hi hzero).fintype_card_le_finrank
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using H

theorem sum_finset_and_subtype_complement (S : Finset E) (f : E→ℝ) :
    (∑ j : ↥S,f j.val)+(∑ j : {j // j∉S},f j.val)=∑ j,f j := by
  classical
  let T := Finset.univ.filter (fun e => e∉S)
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f,
    ← Finset.sum_subtype T (fun _ => by simp [T]) f]
  have H : S=(Finset.univ : Finset E).filter (fun i => i∈S) := by ext; simp
  conv_lhs => rw [H]
  simp only [T,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h (e : E) : e∈Finset.univ.filter (fun i => i∈S) ↔ e∈S := by simp
  by_cases H' : e∈S <;> simp [H',h]

/-- Eliminate a square physical plane block from the tight-row
    incidence matrix, retaining actual independence on outside rows. -/
theorem complement_columns_independent_after_square_block
    (a : E→R→ℝ) (S : Finset E) (W : Finset R)
    (hi : LinearIndependent ℝ a) (hzero : ∀ e∈S,∀ v∉W,a e v=0) (hcard : S.card=W.card) :
    LinearIndependent ℝ (fun e : {e // e∉S} => fun v : {v // v∉W} => a e.val v.val) := by
  classical
  let c (i : ↥S) (v : ↥W) := a i.val v.val
  let L : (↥S→ℝ) →ₗ[ℝ] (↥W→ℝ) := ∑ i : ↥S,LinearMap.smulRight (LinearMap.proj i) (c i)
  have hL (q : ↥S→ℝ) (v : ↥W) : L q v = ∑ i : ↥S,q i*a i.val v.val := by
    simp [L,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c]
  have hLin := confined_columns_independent a S W hi hzero
  have hKer : LinearMap.ker L=(⊥ : Submodule ℝ (↥S→ℝ)) := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    have H : (∑ i : ↥S,q i • c i)=0 := by
      funext v
      have H' := congrFun hq v
      change L q v=0 at H'
      rw [hL] at H'
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c] using H'
    exact funext ((Fintype.linearIndependent_iff.mp hLin) q H)
  have hDims : Module.finrank ℝ (↥S→ℝ)=Module.finrank ℝ (↥W→ℝ) := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using hcard
  have hSur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDims).mp (LinearMap.ker_eq_bot.mp hKer)
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  have dh (v : {v : R // v∉W}) :
      (∑ j : {j : E // j∉S},d j*a j.val v.val)=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hd v
  obtain ⟨q,hq⟩ := hSur (fun v => -(∑ j : {j : E // j∉S},d j*a j.val v.val))
  let b (e : E) := if h : e∈S then q ⟨e,h⟩ else d ⟨e,h⟩
  have hB : (∑ e,b e • a e)=0 := by
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← sum_finset_and_subtype_complement S (fun e => b e*a e v)]
    have hB1 (j : ↥S) : b j.val=q j := by simp [b,j.property]
    have hB2 (j : {j : E // j∉S}) : b j.val=d j := by simp [b,j.property]
    simp_rw [hB1,hB2]
    by_cases hv : v∈W
    · have H := congrFun hq (⟨v,hv⟩ : ↥W)
      change L q ⟨v,hv⟩ = _ at H
      rw [hL] at H
      rw [H,neg_add_cancel]
    · have H : (∑ j : ↥S,q j*a j.val v)=0 :=
        Finset.sum_eq_zero fun j _ => by rw [hzero j.val j.property v hv,mul_zero]
      rw [H,zero_add,dh ⟨v,hv⟩]
  have HB := (Fintype.linearIndependent_iff.mp hi) b hB i.val
  simpa only [b,dif_neg i.property] using HB

#print axioms complement_columns_independent_after_square_block
end
end FKS
