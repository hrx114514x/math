import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section

theorem pratt_seed_trim_small_atoms {α : Type*} [DecidableEq α]
    (A : Finset α) (w : α → ℝ) (u ε : ℝ)
    (hu : 0≤u) (hε : 0≤ε) (hW : ∀ q∈A,0≤w q ∧ w q≤ε)
    (hTot : u≤∑ q∈A,w q) :
    ∃ S⊆A,u≤∑ q∈S,w q ∧ ∑ q∈S,w q≤u+ε := by
  induction A using Finset.induction_on with
  | empty =>
    have h0 : u=0 := le_antisymm (by simpa using hTot) hu
    exact ⟨∅,Finset.empty_subset _,by simp [h0,hε]⟩
  | @insert q A hq ih =>
    have hA : ∀ p∈A,0≤w p ∧ w p≤ε := fun p hp=>hW p (Finset.mem_insert_of_mem hp)
    by_cases H : u≤∑ p∈A,w p
    · obtain ⟨S,hSA,hSL,hSU⟩ := ih hA H
      exact ⟨S,hSA.trans (Finset.subset_insert _ _),hSL,hSU⟩
    · exact ⟨insert q A,Finset.Subset.rfl,hTot,by
        rw [Finset.sum_insert hq]
        have hWq := (hW q (Finset.mem_insert_self _ _)).2
        linarith only [hWq,lt_of_not_ge H]⟩

/-- Exact finite trimming step of the two-spread induction:
retain weights between 4cD and 5cD, with reciprocal mass bound
coming from the genuine positive termwise kernel lower bound. -/
theorem pratt_seed_trim_kernel (A : Finset ℕ) (G : ℕ → ℝ) (c D g : ℝ)
    (hc : 0≤c) (hD : 0≤D) (hg : 0<g)
    (hW : ∀ q∈A,0<q ∧ g≤G q ∧ G q/(q:ℝ)≤c*D)
    (hTot : 4*c*D≤∑ q∈A,G q/(q:ℝ)) :
    ∃ S⊆A, 4*c*D≤∑ q∈S,G q/(q:ℝ) ∧
      (∑ q∈S,G q/(q:ℝ))≤5*c*D ∧ ∑ q∈S,1/(q:ℝ)≤5*c*D/g := by
  obtain ⟨S,hS,hL,hU⟩ := pratt_seed_trim_small_atoms A (fun q=>G q/(q:ℝ))
    (4*c*D) (c*D) (by positivity) (by positivity) (by
      intro q hq
      obtain ⟨hq,hG,hU⟩ := hW q hq
      refine ⟨div_nonneg (hg.le.trans hG) (by positivity),hU⟩) hTot
  have hU' : (∑ q∈S,G q/(q:ℝ))≤5*c*D := by linarith only [hU]
  refine ⟨S,hS,hL,hU',?_⟩
  apply (le_div_iff₀ hg).mpr
  rw [Finset.sum_mul]
  apply le_trans _ hU'
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hq0,hqG,_⟩ := hW q (hS hq)
  have hqR : (0:ℝ)<q := by exact_mod_cast hq0
  rw [div_mul_eq_mul_div]
  simp only [one_mul]
  exact div_le_div_of_nonneg_right hqG hqR.le

#print axioms pratt_seed_trim_kernel
end
end Pratt

