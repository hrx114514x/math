import Suite.FranklV22YZForecastReceiver
open scoped BigOperators
namespace FranklV22YZActualCoarsening
open Finset FranklV10MaskedKLDefect FranklV10MaskedConstants
variable {J : Type*} [Fintype J]
noncomputable def contextMass (c : J→ℝ) (S : Finset J) : ℝ := ∑ i∈S,c i
noncomputable def postIn (u c : J→ℝ) (S : Finset J) : ℝ := contextMass u S/contextMass c S
theorem actual_cell_mean (u c : J→ℝ) (S : Finset J)
    (hu : ∀ i,0≤u i) (hc : ∀ i,u i≤c i) (hS : 0<contextMass c S) :
    ∑ i∈S,(c i/contextMass c S)*(u i/c i)=postIn u c S := by
  unfold postIn
  change _ = (∑ i∈S,u i)/contextMass c S
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hci : c i=0
  · have hui : u i=0 := le_antisymm (hci ▸ hc i) (hu i)
    simp [hci,hui]
  · field_simp [hci,hS.ne']
    ring
theorem actual_cell_normalizes (c : J→ℝ) (S : Finset J) (hS : 0<contextMass c S) :
    ∑ i∈S,c i/contextMass c S = 1 := by
  rw [← Finset.sum_div]
  exact div_self hS.ne'
theorem receiver_on_literal_cell (u c : J→ℝ) (S : Finset J) (q : ℝ)
    (hu : ∀ i,0≤u i) (hc : ∀ i,u i≤c i) (hS : 0<contextMass c S) :
    (∑ i∈S,(c i/contextMass c S)*bernKL q (u i/c i)) =
      (∑ i∈S,(c i/contextMass c S)*bernKL (postIn u c S) (u i/c i)) +
      bernKL q (postIn u c S) := by
  classical
  let w : S → ℝ := fun i => c i/contextMass c S
  let p : S → ℝ := fun i => u i/c i
  have hn : ∑ i,w i = 1 := by
    unfold w
    rw [Finset.sum_coe_sort S (fun i => c i/contextMass c S)]
    exact actual_cell_normalizes c S hS
  have hm : ∑ i,w i*p i=postIn u c S := by
    unfold w p
    rw [Finset.sum_coe_sort S (fun i => (c i/contextMass c S)*(u i/c i))]
    exact actual_cell_mean u c S hu hc hS
  have H := FranklV22YZForecastReceiver.actual_receiver_split w p (postIn u c S) q hn hm
  unfold w p at H
  rw [Finset.sum_coe_sort S (fun i => (c i/contextMass c S)*bernKL q (u i/c i)),
      Finset.sum_coe_sort S (fun i => (c i/contextMass c S)*bernKL (postIn u c S) (u i/c i))] at H
  exact H
end FranklV22YZActualCoarsening
#print axioms FranklV22YZActualCoarsening.receiver_on_literal_cell
