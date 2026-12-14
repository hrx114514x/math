import Suite.PrattV40QuantitativeActualExcessWindows
import Suite.PrattV40QuantitativeShiftedExcessCount
import Suite.PrattV40QuantitativeMultiMajorityWindow

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def testWindowPrefixGood (m : ℕ → ℕ) (start len : ℕ) (base scale eta : ℝ) : Prop :=
  let W := Finset.Ico start (start+len)
  3*scale ≤ (∑ i ∈ W,Real.log (m i:ℝ)) ∧
    (∑ i ∈ W,Real.log (m i:ℝ)) ≤ scale^2 ∧
    (∑ i ∈ W,highPrimeCost base (m i)) ≤ eta*scale

theorem source_prefix_window_test_count_exact (m : ℕ → ℕ) (W : Finset ℕ)
    (h N off : ℕ) (base scale eta A B μ ρ τ : ℝ)
    (hbase : 0 < base) (hL : 2*A ≤ Real.log base) (hAB : A ≤ B)
    (hη : 0 < eta) (hscale : 0 < scale)
    (hρ : 0 ≤ ρ) (hE : eta*scale/2 < B-A)
    (hOld : 4*scale ≤ μ*N) (hUp : (N:ℝ)*A+eta*scale/2 ≤ scale^2)
    (hLength : μ*(N:ℝ) ≤ 5*scale)
    (hW : ∀ a ∈ W,a+off+N ≤ h)
    (hDef : (((W.filter (fun a => (∑ i ∈ Finset.Ico (a+off) (a+off+N),
      min (Real.log (m i:ℝ)) A) ≤ μ*N)).card:ℝ)) ≤ τ*h)
    (hBudget : (∑ i ∈ Finset.range h,
      (min (Real.log (m i:ℝ)) B-min (Real.log (m i:ℝ)) A)) ≤ ρ*μ*h) :
    (((W.filter (fun a => ¬testWindowPrefixGood m (a+off) N base scale eta)).card:ℝ))
      ≤ τ*h+10*ρ*h/eta := by
  let D := W.filter (fun a => (∑ i ∈ Finset.Ico (a+off) (a+off+N),
      min (Real.log (m i:ℝ)) A) ≤ μ*N)
  let e := fun i => min (Real.log (m i:ℝ)) B-min (Real.log (m i:ℝ)) A
  let E := W.filter (fun a => eta*scale/2 ≤ ∑ i ∈ Finset.Ico (a+off) (a+off+N),e i)
  have he (i : ℕ) : 0 ≤ e i := sub_nonneg.mpr (min_le_min le_rfl hAB)
  have hECount := source_shifted_expensive_window_count W h N off e μ ρ eta scale 5
    hρ hη hscale (fun i _ => he i) hW hBudget hLength
  have hsub : W.filter (fun a => ¬testWindowPrefixGood m (a+off) N base scale eta) ⊆ D ∪ E := by
    intro a ha
    obtain ⟨haW,ha⟩ := Finset.mem_filter.mp ha
    by_contra! hFail
    have hDef' : μ*N <
      ∑ i ∈ Finset.Ico (a+off) (a+off+N), min (Real.log (m i:ℝ)) A :=
      lt_of_not_ge (fun h => hFail (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haW,h⟩)))
    have hE' : (∑ i ∈ Finset.Ico (a+off) (a+off+N),e i) < eta*scale/2 :=
      lt_of_not_ge (fun h => hFail (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haW,h⟩)))
    let R := Finset.Ico (a+off) (a+off+N)
    have hR : R.card = N := by simp [R,Nat.card_Ico]
    have hWin := actual_excess_yields_multi_window_upper R m base A B (eta*scale/2)
      hbase hL hAB hE hE'.le
    have hLog : (∑ i ∈ R,min (Real.log (m i:ℝ)) A) ≤ ∑ i ∈ R,Real.log (m i:ℝ) :=
      Finset.sum_le_sum (fun i _ => min_le_left _ _)
    apply ha
    change 3*scale ≤ (∑ i ∈ R,Real.log (m i:ℝ)) ∧
      (∑ i ∈ R,Real.log (m i:ℝ)) ≤ scale^2 ∧
      (∑ i ∈ R,highPrimeCost base (m i)) ≤ eta*scale
    refine ⟨(by linarith : 3*scale ≤ 4*scale).trans (hOld.trans (hDef'.le.trans hLog)),?_,?_⟩
    · rw [hR] at hWin
      exact hWin.1.trans hUp
    · linarith [hWin.2]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le D E)
  have hc' : ((((W.filter (fun a => ¬testWindowPrefixGood m (a+off) N base scale eta)).card):ℝ)) ≤
      (D.card:ℝ)+(E.card:ℝ) := by exact_mod_cast hc
  exact hc'.trans (add_le_add hDef (by simpa only [E,show (2:ℝ)*5=10 by norm_num] using hECount))

#print axioms source_prefix_window_test_count_exact
end
end QuantitativePratt

