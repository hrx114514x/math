import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def retainProb (u : ℝ) (x : I→Bool) : ℝ := ∏ i, if x i then u else 1-u
def retained (x : I→Bool) (T : Finset I) : Finset I := T.filter (fun i => x i=true)

theorem retainProb_nonneg (u : ℝ) (h0 : 0≤u) (h1 : u≤1) (x : I→Bool) :
    0≤retainProb u x := by
  unfold retainProb
  exact Finset.prod_nonneg (fun i _ => by split <;> linarith)

theorem retainProb_total (u : ℝ) : (∑ x : I→Bool,retainProb u x)=1 := by
  let K (_ : I) (b : Bool) := if b then u else 1-u
  calc
    _ = ∏ i,∑ b,K i b := (Fintype.prod_sum K).symm
    _ = 1 := by simp [K,Fintype.sum_bool]

theorem retainProb_marginal (u : ℝ) (j : I) :
    (∑ x : I→Bool,retainProb u x*(if x j then 1 else 0))=u := by
  let K (i : I) (b : Bool) : ℝ := if i=j then (if b then u else 0) else (if b then u else 1-u)
  have h (x : I→Bool) :
      retainProb u x*(if x j then 1 else 0)=∏ i,K i (x i) := by
    by_cases h : x j=true
    · simp [h,retainProb]
      apply Finset.prod_congr rfl
      intro i _
      by_cases b : i=j
      · subst i
        simp [K,h]
      · simp [K,b]
    · simp [h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [K,h])
  simp_rw [h]
  rw [←Fintype.prod_sum K,Finset.prod_eq_single j]
  · simp [K,Fintype.sum_bool]
  · intro i _ hi
    simp [K,hi,Fintype.sum_bool]
  · simp

/-- The exact averaging step in the complete-reference reset argument.
The increment premise is the conclusion needed from conditional entropy's
chain rule and strong subadditivity; no quantum entropy is asserted here. -/
theorem retainProb_supermodular_contraction (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (f : Finset I→ℝ) (f0 : f ∅=0)
    (inc : ∀ S T : Finset I, S⊆T → ∀ i, i∉T →
      f (insert i S)-f S≤f (insert i T)-f T)
    (T : Finset I) :
    (∑ x : I→Bool,retainProb u x*f (retained x T))≤u*f T := by
  induction T using Finset.induction_on with
  | empty => simp [retained,f0]
  | insert i T ih rec =>
    have step (x : I→Bool) :
        f (retained x (insert i T))≤f (retained x T)+(if x i then 1 else 0)*(f (insert i T)-f T) := by
      have sub : retained x T⊆T := Finset.filter_subset _ _
      by_cases h : x i=true
      · have he : retained x (insert i T)=insert i (retained x T) := by
          ext j
          by_cases q : j=i
          · subst j
            simp [retained,h]
          · simp [retained,q]
        rw [he]
        simp only [h,if_true,one_mul]
        linarith [inc (retained x T) T sub i ih]
      · have he : retained x (insert i T)=retained x T := by
          ext j
          by_cases q : j=i
          · subst j
            simp [retained,h]
          · simp [retained,q]
        simp [he,h]
    calc
      _ ≤ ∑ x : I→Bool, retainProb u x*
          (f (retained x T)+(if x i then 1 else 0)*(f (insert i T)-f T)) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (step x) (retainProb_nonneg u u0 u1 x))
      _ = (∑ x : I→Bool,retainProb u x*f (retained x T))+u*(f (insert i T)-f T) := by
        simp only [mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul,retainProb_marginal]
      _ ≤ u*f (insert i T) := by linarith

#print axioms retainProb_supermodular_contraction
end
end LeanSuite.PPTSlot
