import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace FranklV10ExpectedJoin
open Finset Real
open scoped Classical
noncomputable section
variable {A T K J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

def productMass (μ : A → ℝ) (x : J → A) := ∏ j, μ (x j)
def partnerMean (μ : A → ℝ) (a : A → T → ℝ) (t : T) := ∑ b, μ b*a b t

/-- The iid partner expectation at a fixed own family and fixed slot label. -/
theorem product_condition (μ : A → ℝ) (a : A → T → ℝ)
    (s : J) (b : A) (t : T) :
    (∑ x : J → A, if x s=b then productMass μ x * ∏ j ∈ univ.erase s,a (x j) t else 0) =
      μ b * (partnerMean μ a t) ^ (Fintype.card J-1) := by
  let g : J → A → ℝ := fun j u => if j=s then (if u=b then μ u else 0) else μ u*a u t
  have hprod (x : J → A) :
      (if x s=b then productMass μ x * ∏ j ∈ univ.erase s,a (x j) t else 0) =
        ∏ j,g j (x j) := by
    rw [← univ.prod_erase_mul (fun j => g j (x j)) (mem_univ s)]
    have he : (∏ j ∈ univ.erase s,g j (x j)) =
      (∏ j ∈ univ.erase s, μ (x j))*(∏ j ∈ univ.erase s,a (x j) t) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      simp [g,ne_of_mem_erase hj]
    rw [he]
    by_cases hx : x s=b
    · unfold productMass
      rw [if_pos hx,← univ.prod_erase_mul (fun j => μ (x j)) (mem_univ s)]
      simp [g,hx] <;> ring
    · simp [g,hx]
  have hg : (Fintype.piFinset (fun _ : J => (univ : Finset A))) = univ := by ext x; simp
  simp_rw [hprod]
  rw [← hg,Finset.sum_prod_piFinset,
    ← univ.prod_erase_mul (fun j => ∑ u,g j u) (mem_univ s)]
  have hs : (∑ u,g s u)=μ b := by simp [g]
  rw [hs]
  have ho : (∏ j ∈ univ.erase s,∑ u,g j u)=
      ∏ j ∈ univ.erase s,partnerMean μ a t := by
    apply prod_congr rfl
    intro j hj
    simp [g,ne_of_mem_erase hj,partnerMean]
  rw [ho,prod_const,card_erase_of_mem (mem_univ s),card_univ,mul_comm]

theorem slot_expectation (μ : A → ℝ) (a : A → T → ℝ)
    (S : A → Finset K) (w : A → K → ℝ) (label : A → K → T) (s : J) :
    (∑ x : J → A, productMass μ x *
        ∑ v ∈ S (x s), w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v))) =
    ∑ b, μ b * ∑ v ∈ S b,w b v*(partnerMean μ a (label b v))^(Fintype.card J-1) := by
  have hslot (x : J → A) :
      productMass μ x * (∑ v ∈ S (x s), w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v))) =
      ∑ b, (∑ v ∈ S b, w b v *
        (if x s=b then productMass μ x*(∏ j ∈ univ.erase s,a (x j) (label b v)) else 0)) := by
    classical
    rw [sum_eq_single (x s)]
    · simp only [if_pos rfl,mul_sum]
      apply sum_congr rfl; intro v hv; simp; ring
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  simp_rw [hslot]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum,product_condition]
  ring

/-- Complete expectation lift for a pointwise deterministic join lower bound.
The weight of each slot and its output label depend only on that slot's own
family. Partner draws are independent with the same supplied distribution.
The parameter p is any common upper bound on expected presence, expressed
by the equivalent lower bound on expected absence. -/
theorem iid_expected_lower_bound (μ : A → ℝ) (a : A → T → ℝ)
    (S : A → Finset K) (w : A → K → ℝ) (label : A → K → T)
    (F : (J → A) → ℝ) (p : ℝ)
    (hμ : ∀ b,0≤μ b) (hw : ∀ b,∀ v∈S b,0≤w b v)
    (hp : p≤1) (habs : ∀ t,1-p≤partnerMean μ a t)
    (hdet : ∀ x, (∑ s,∑ v ∈ S (x s),w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v))) ≤ F x) :
    (Fintype.card J:ℝ)*(1-p)^(Fintype.card J-1) *
      (∑ b, μ b*∑ v ∈ S b,w b v) ≤ (∑ x : J → A, productMass μ x*F x) := by
  have hineq : (∑ x : J → A, productMass μ x *
    (∑ s,∑ v ∈ S (x s),w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v)))) ≤
    (∑ x : J → A, productMass μ x*F x) := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hdet x) (prod_nonneg (fun j _ => hμ (x j)))
  apply le_trans _ hineq
  have hcalc : (∑ x : J → A, productMass μ x *
        (∑ s,∑ v ∈ S (x s),w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v)))) =
      ∑ s,∑ x : J → A, productMass μ x *
        (∑ v ∈ S (x s),w (x s) v*(∏ j ∈ univ.erase s,a (x j) (label (x s) v))) := by
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [hcalc]
  simp_rw [slot_expectation μ a S w label]
  simp only [sum_const,nsmul_eq_mul,card_univ]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (1-p)^(Fintype.card J-1) * (∑ b,μ b*∑ v ∈ S b,w b v) =
    ∑ b,μ b*∑ v ∈ S b,w b v*(1-p)^(Fintype.card J-1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [← mul_assoc, mul_comm ((1-p)^_),mul_assoc,mul_sum]
    apply congrArg (fun x => μ b*x)
    apply sum_congr rfl
    intro v _
    ring
  rw [he]
  apply sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (hμ b)
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hp) (habs _ ) _) (hw b v hv)

end
end FranklV10ExpectedJoin
#print axioms FranklV10ExpectedJoin.iid_expected_lower_bound
