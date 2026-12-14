import Suite.PrattV40QuantitativeActualExcessWindows
import Suite.PrattV40QuantitativeShiftedExcessCount

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def testWindowContinuationGood (m : ℕ → ℕ) (start s J : ℕ) (base v eta : ℝ) : Prop :=
  let W := Finset.Ico start (start+(s+J))
  (∑ i ∈ W,Real.log (m i:ℝ)) ≤ v^2 ∧
    (∑ i ∈ W,highPrimeCost base (m i)) ≤ eta*v ∧
    8*v ≤ ∑ i ∈ Finset.Ico start (start+s),Real.log (m i:ℝ)

theorem source_continuation_window_test_count_exact (m : ℕ → ℕ) (W : Finset ℕ)
    (h s J off : ℕ) (base v eta A B μ ρ τ : ℝ)
    (hbase : 0 < base) (hL : 2*A ≤ Real.log base) (hAB : A ≤ B)
    (hη : 0 < eta) (hv : 0 < v)
    (hρ : 0 ≤ ρ) (hE : eta*v/2 < B-A)
    (hOld : 10*v ≤ μ*s) (hUp : ((s+J:ℕ):ℝ)*A+eta*v/2 ≤ v^2)
    (hLength : μ*((s+J:ℕ):ℝ) ≤ 12*v)
    (hW : ∀ a ∈ W,a+off+(s+J) ≤ h)
    (hDef : (((W.filter (fun a => (∑ i ∈ Finset.Ico (a+off) (a+off+s),
      min (Real.log (m i:ℝ)) A) ≤ μ*s)).card:ℝ)) ≤ τ*h)
    (hBudget : (∑ i ∈ Finset.range h,
      (min (Real.log (m i:ℝ)) B-min (Real.log (m i:ℝ)) A)) ≤ ρ*μ*h) :
    (((W.filter (fun a => ¬testWindowContinuationGood m (a+off) s J base v eta)).card:ℝ))
      ≤ τ*h+24*ρ*h/eta := by
  let D := W.filter (fun a => (∑ i ∈ Finset.Ico (a+off) (a+off+s),
      min (Real.log (m i:ℝ)) A) ≤ μ*s)
  let e := fun i => min (Real.log (m i:ℝ)) B-min (Real.log (m i:ℝ)) A
  let E := W.filter (fun a => eta*v/2 ≤ ∑ i ∈ Finset.Ico (a+off) (a+off+(s+J)),e i)
  have he (i : ℕ) : 0 ≤ e i := sub_nonneg.mpr (min_le_min le_rfl hAB)
  have hECount := source_shifted_expensive_window_count W h (s+J) off e μ ρ eta v 12
    hρ hη hv (fun i _ => he i) hW hBudget hLength
  have hsub : W.filter (fun a => ¬testWindowContinuationGood m (a+off) s J base v eta) ⊆ D ∪ E := by
    intro a ha
    obtain ⟨haW,ha⟩ := Finset.mem_filter.mp ha
    by_contra! hFail
    have hDef' : μ*s <
      ∑ i ∈ Finset.Ico (a+off) (a+off+s), min (Real.log (m i:ℝ)) A :=
      lt_of_not_ge (fun h => hFail (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haW,h⟩)))
    have hE' : (∑ i ∈ Finset.Ico (a+off) (a+off+(s+J)),e i) < eta*v/2 :=
      lt_of_not_ge (fun h => hFail (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haW,h⟩)))
    let R := Finset.Ico (a+off) (a+off+(s+J))
    have hR : R.card = s+J := by simp [R,Nat.card_Ico]
    have hWin := actual_excess_yields_multi_window_upper R m base A B (eta*v/2)
      hbase hL hAB hE hE'.le
    have hLog : (∑ i ∈ Finset.Ico (a+off) (a+off+s),min (Real.log (m i:ℝ)) A) ≤
        ∑ i ∈ Finset.Ico (a+off) (a+off+s),Real.log (m i:ℝ) :=
      Finset.sum_le_sum (fun i _ => min_le_left _ _)
    apply ha
    change (∑ i ∈ R,Real.log (m i:ℝ)) ≤ v^2 ∧
      (∑ i ∈ R,highPrimeCost base (m i)) ≤ eta*v ∧
      8*v ≤ ∑ i ∈ Finset.Ico (a+off) (a+off+s),Real.log (m i:ℝ)
    refine ⟨?_,?_,(by linarith : 8*v ≤ 10*v).trans (hOld.trans (hDef'.le.trans hLog))⟩
    · rw [hR] at hWin
      exact hWin.1.trans hUp
    · linarith [hWin.2]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le D E)
  have hc' : ((((W.filter (fun a => ¬testWindowContinuationGood m (a+off) s J base v eta)).card):ℝ)) ≤
      (D.card:ℝ)+(E.card:ℝ) := by exact_mod_cast hc
  exact hc'.trans (add_le_add hDef (by simpa only [E,show (2:ℝ)*12=24 by norm_num] using hECount))

#print axioms source_continuation_window_test_count_exact
end
end QuantitativePratt

