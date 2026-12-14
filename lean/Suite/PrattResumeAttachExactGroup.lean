import Suite.PrattResumeAttachBoundedMain
import Suite.PrattResumePathCoefficients

namespace Pratt
open scoped BigOperators
noncomputable section

def prattAttachSuffixWeight (q : ℕ) (τ : ℝ) (w : List ℕ) : ℝ :=
  τ^w.length*(q:ℝ)/(readPrimePath q w:ℝ)

def prattAttachTrueWeight (q : ℕ) (τ : ℝ) : List ℕ→ℝ
  | [] => 0
  | m::w => (1/(m:ℝ))*prattAttachSuffixWeight (m*q+1) τ w

/-- The exact source weight uses 1/m on the first edge, and the exact
    product of prime ratios (not 1/h) on the tiny suffix. -/
theorem pratt_attach_true_weight_domination (q : ℕ) (τ : ℝ) (hτ : 1≤τ)
    (w : List ℕ) (hM : ∀ m∈w,2≤m) :
    0≤prattAttachTrueWeight q τ w ∧
      prattAttachTrueWeight q τ w≤(w.map (fun m : ℕ=>τ/(m:ℝ))).prod := by
  cases w with
  | nil => simp [prattAttachTrueWeight]
  | cons m w =>
    let p := m*q+1
    have hp : 0<p := by unfold p; omega
    have H := primePath_harmonic_weight w p hp (fun h hm=>hM _ (List.mem_cons_of_mem _ hm))
      τ (zero_le_one.trans hτ)
    have hτpositive : 0≤τ := zero_le_one.trans hτ
    refine ⟨by unfold prattAttachTrueWeight prattAttachSuffixWeight; positivity,?_⟩
    have H₁ : (1:ℝ)/(m:ℝ)≤τ/(m:ℝ) := div_le_div_of_nonneg_right hτ (by positivity)
    change (1/(m:ℝ))*prattAttachSuffixWeight p τ w≤(τ/(m:ℝ))*(w.map (fun m : ℕ=>τ/(m:ℝ))).prod
    exact mul_le_mul H₁ H (by unfold prattAttachSuffixWeight; positivity) (by positivity)

theorem pratt_attach_first_group_bound (q m : ℕ) (τ a : ℝ) (hτ : 0≤τ) (hm : 0<m)
    (S : Finset (List ℕ)) (R : Finset (List ℕ))
    (hR : ∀ w∈S, w.head?=some m → w.tail∈R)
    (hA : ∑ w∈R,prattAttachSuffixWeight (m*q+1) τ w≤a) :
    ∑ w∈S.filter (fun w=>w.head?=some m),prattAttachTrueWeight q τ w≤a/(m:ℝ) := by
  classical
  let X := S.filter (fun w=>w.head?=some m)
  have hSub : X.image List.tail⊆R := by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    obtain ⟨hz,hhead⟩:=Finset.mem_filter.mp hz
    exact hR z hz hhead
  have hInj : ∀ x∈X,∀ y∈X,List.tail x=List.tail y → x=y := by
    intro x hx y hy he
    have hxH := (Finset.mem_filter.mp hx).2
    have hyH := (Finset.mem_filter.mp hy).2
    cases x with
    | nil => simp at hxH
    | cons a x =>
      cases y with
      | nil => simp at hyH
      | cons b y =>
        simp only [List.head?_cons,Option.some.injEq] at hxH hyH
        subst a b
        exact congrArg (List.cons m) he
  have hTrue (w : List ℕ) (hw : w∈X) :
      prattAttachTrueWeight q τ w=(1/(m:ℝ))*prattAttachSuffixWeight (m*q+1) τ w.tail := by
    have H := (Finset.mem_filter.mp hw).2
    cases w with
    | nil => simp at H
    | cons n w => simp only [List.head?_cons,Option.some.injEq] at H; subst n; rfl
  change (∑ w∈X,prattAttachTrueWeight q τ w)≤_
  rw [Finset.sum_congr rfl hTrue]
  rw [← Finset.mul_sum,← Finset.sum_image hInj]
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hSub
    (fun w _ _=>by unfold prattAttachSuffixWeight; positivity)).trans hA) (by positivity)).trans_eq (by ring)

#print axioms pratt_attach_true_weight_domination
#print axioms pratt_attach_first_group_bound
end
end Pratt
