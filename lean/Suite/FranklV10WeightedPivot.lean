import Suite.FranklV10WeightedField
import Suite.FranklV10ThreeStrong
import Suite.FranklPivotAccounting

namespace FranklV10WeightedPivot
open Finset Real FranklV10WeightedField FranklPivotAccounting
  FranklV10ScalarComplete FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
open scoped Classical
noncomputable section
variable {X P A : Type*} [DecidableEq X] [DecidableEq P]

/-- External-field pivot assembly with actual max-over-profile weighted
partition, and all quantified normalized-budget hypotheses discharged.
The induction must supply the lower bounds on the conditioned partitions. -/
theorem weighted_pivot_harmonic
    (S : Finset X) (row dist : ℕ→Finset X) (profile : X→P) (f : X→ℝ)
    (H : Finset A) (e : A→ℕ) (w : A→ℝ) (φ : ℕ→ℝ) (hφ : Antitone φ)
    (m : ℕ) (hm : 0<m)
    (hRow : ∀ i<m,row i⊆S) (hDist : ∀ i<m-1,dist i⊆row i)
    (hSep : ∀ i<m,∀ j<m,i<j → Disjoint ((dist i).image profile) ((row j).image profile))
    (he : ∀ a∈H,e a≤m) (hw : ∀ a∈H,0≤w a)
    (c : ℕ→ℝ) (hc : ∀ h<m-1,0≤c h ∧ c h≤1) (W : ℝ)
    (hrow : ∀ j<m,exp (rowScore H e w j+φ j) ≤ partition (row j) profile f)
    (hdist : ∀ j<m-1,c j*exp (rowScore H e w j+φ j) ≤ partition (dist j) profile f)
    (hpay : (W ≤ ∑ h ∈ range (m-1), charge m ((h:ℝ)+1) (c h)) ∨
      (m=3 ∧ 1/2≤c 1 ∧ W ≤ harmonic 1*c 0 + harmonic 2*c 1)) :
    (∑ a ∈ H,((e a:ℝ)/(m:ℝ))*w a) + (∑ j ∈ range m,φ j)/(m:ℝ) + W ≤
      log (partition S profile f) := by
  let x := fun j => exp (rowScore H e w j+φ j)
  let Z := partition S profile f
  have hAA (k : ℕ) (hk : k<m) : budget x c k ≤ Z := by
    have hp := pivot_partition_bound S row dist k (fun j hj => hRow j (hj.trans_lt hk))
      (fun j hj => hDist j (by omega)) profile f
      (fun i hi j hj hij => hSep i (hi.trans_lt hk) j (hj.trans_lt hk) hij)
    unfold budget
    exact (add_le_add (hrow k hk)
      (sum_le_sum (fun i hi => hdist i (by have := mem_range.mp hi; omega)))).trans hp
  have hZ : 0<Z := by
    have hp := hAA 0 hm
    simp [budget,x] at hp
    exact (exp_pos _).trans_le hp
  have hx : ∀ j<m,0<x j := fun _ _ => exp_pos _
  have ho : Antitone x := fun i j hij =>
    exp_monotone (add_le_add (rowScore_antitone H e w hw hij) (hφ hij))
  have hL : (∑ j ∈ range m,log (x j))/(m:ℝ) =
    (∑ a ∈ H,((e a:ℝ)/(m:ℝ))*w a)+(∑ j ∈ range m,φ j)/(m:ℝ) := by
    simp only [x,log_exp]
    rw [sum_add_distrib,add_div,average_rowScore H e w m he]
  rcases hpay with hpay | ⟨rfl,hd,hW⟩
  · have hmain := scalar_all m x c Z hm hZ hx ho hc hAA
    unfold objective at hmain
    rw [hL] at hmain
    exact (add_le_add_left hpay _).trans hmain
  · have hmain := FranklV10ThreeStrong.scalar_three_linear_prices x c Z hZ hx ho hc hAA hd
    norm_num at hL ⊢
    rw [hL] at hmain
    dsimp [Z] at hmain
    linarith only [hmain,hW]

end
end FranklV10WeightedPivot
#print axioms FranklV10WeightedPivot.weighted_pivot_harmonic
