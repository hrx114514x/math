import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelDeficit {ι : Type*} (Q : Finset ι) (c v : ι→ℝ) : ℝ :=
  ∑ q∈Q,max 0 (c q-v q)

/-- Exact factor-two identity, separating the signed total fluctuation
    from the missing-mass term in the source's L¹ theorem. -/
theorem pratt_label_l1_deficit_identity {ι : Type*} (Q : Finset ι) (c v : ι→ℝ) :
    (∑ q∈Q,|v q-c q|)=2*prattLabelDeficit Q c v+∑ q∈Q,(v q-c q) := by
  unfold prattLabelDeficit
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases H : c q≤v q
  · rw [abs_of_nonneg (sub_nonneg.mpr H),max_eq_left (sub_nonpos.mpr H)]
    ring
  · have H' := le_of_not_ge H
    rw [abs_of_nonpos (sub_nonpos.mpr H'),max_eq_right (sub_nonneg.mpr H')]
    ring

/-- Missing mass on any finite tail is bounded below by all the c-mass
    in that tail, minus just the c-mass of observed labels. -/
theorem pratt_label_deficit_lower {ι : Type*} (Q T S : Finset ι) (c v : ι→ℝ)
    (hT : T⊆Q) (hS : ∀ q∈T,q∉S→v q=0) (hc : ∀ q∈T,0≤c q) :
    (∑ q∈T,c q)-(∑ q∈T∩S,c q)≤prattLabelDeficit Q c v := by
  classical
  have H : (∑ q∈T∩S,c q)+(∑ q∈T.filter (fun q=>q∉S),c q)=∑ q∈T,c q := by
    have E : T∩S=T.filter (fun q=>q∈S) := by ext; simp
    rw [E,Finset.sum_filter_add_sum_filter_not]
  have HH : (∑ q∈T.filter (fun q=>q∉S),c q)≤prattLabelDeficit Q c v := by
    unfold prattLabelDeficit
    calc
      _ = ∑ q∈T.filter (fun q=>q∉S),max 0 (c q-v q) := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hq₁,hq₂⟩:=Finset.mem_filter.mp hq
        rw [hS q hq₁ hq₂,sub_zero,max_eq_right (hc q hq₁)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq=>hT (Finset.mem_filter.mp hq).1) (fun q _ _=>le_max_left _ _)
  linarith only [H,HH]

theorem pratt_label_deficit_upper {ι : Type*} (Q S : Finset ι) (c v : ι→ℝ)
    (hS : S⊆Q) (hc : ∀ q∈Q,0≤c q) (hv : ∀ q∈Q,0≤v q) :
    prattLabelDeficit Q c v≤(∑ q∈S,|v q-c q|)+(∑ q∈Q.filter (fun q=>q∉S),c q) := by
  classical
  unfold prattLabelDeficit
  rw [←Finset.sum_filter_add_sum_filter_not Q (fun q=>q∈S) (fun q=>max 0 (c q-v q))]
  have E : Q.filter (fun q=>q∈S)=S := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨hS h,h⟩⟩
  rw [E]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro q hq
    exact max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)
  · apply Finset.sum_le_sum
    intro q hq
    have h := (Finset.mem_filter.mp hq).1
    exact max_le (hc q h) (sub_le_self _ (hv q h))

#print axioms pratt_label_l1_deficit_identity
#print axioms pratt_label_deficit_lower
#print axioms pratt_label_deficit_upper
end
end Pratt
