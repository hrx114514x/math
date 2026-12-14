import Suite.FranklV22YZSecondPhysicalDual
namespace FranklV22YZActualConditionalGate
open Real Set Finset
open scoped BigOperators
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
def traceMass (w : I→ℝ) (trace : I→C) (k : C) : ℝ :=
  ∑ i, if trace i=k then w i else 0
noncomputable def tracePosterior (w : I→ℝ) (trace : I→C) (k : C) (i : I) : ℝ :=
  if traceMass w trace k=0 then w i else (if trace i=k then w i else 0)/traceMass w trace k

theorem traceMass_nonneg (w : I→ℝ) (trace : I→C) (hw : ∀ i,0≤w i) (k : C) :
    0≤traceMass w trace k := by
  unfold traceMass
  exact sum_nonneg (fun i _ => by split_ifs <;> simp [hw])
theorem traceMass_total (w : I→ℝ) (trace : I→C) (hW : ∑ i,w i=1) :
    ∑ k,traceMass w trace k=1 := by
  unfold traceMass
  rw [sum_comm]
  simpa [eq_comm] using hW
theorem tracePosterior_nonneg (w : I→ℝ) (trace : I→C) (hw : ∀ i,0≤w i) (k : C) (i : I) :
    0≤tracePosterior w trace k i := by
  unfold tracePosterior
  split_ifs <;> simp [hw,div_nonneg,traceMass_nonneg w trace hw]
theorem tracePosterior_total (w : I→ℝ) (trace : I→C) (hW : ∑ i,w i=1) (k : C) :
    ∑ i,tracePosterior w trace k i=1 := by
  by_cases H : traceMass w trace k=0
  · simpa only [tracePosterior,if_pos H] using hW
  · simp only [tracePosterior,if_neg H,←sum_div]
    change traceMass w trace k/traceMass w trace k=1
    exact div_self H
theorem tracePosterior_reassembles (w : I→ℝ) (trace : I→C) (hw : ∀ i,0≤w i) (i : I) :
    ∑ k,traceMass w trace k*tracePosterior w trace k i=w i := by
  have F (k : C) : traceMass w trace k*tracePosterior w trace k i =
      if trace i=k then w i else 0 := by
    by_cases H : traceMass w trace k=0
    · by_cases J : trace i=k
      · have Q : w i≤traceMass w trace k := by
          unfold traceMass
          have T := single_le_sum
            (f:=fun u=>if trace u=k then w u else 0)
            (fun j (_ : j∈(univ : Finset I))=>by dsimp only; split_ifs <;> simp [hw]) (mem_univ i)
          simpa [J] using T
        have O : w i=0 := le_antisymm (Q.trans_eq H) (hw i)
        simp [tracePosterior,H,J,O]
      · simp [tracePosterior,H,J]
    · simp [tracePosterior,H,mul_div_cancel₀]
  simp_rw [F]
  simp [eq_comm]
#print axioms tracePosterior_reassembles
end FranklV22YZActualConditionalGate
