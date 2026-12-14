import Suite.PrattV40QuantitativeFullClockMarkTables
import Suite.PrattV40QuantitativeActualMultiCountableContinuation

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceVirtualSingleMarkTable {L : Finset ℕ} (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
    (m : ℕ) (c : Pratt.PrattFKLState L) (n eta : ℝ) (s J : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime) :
    ∀ p : T, Finset (Fin p.val) :=
  sourceFullSingleClockMarks T hT (sourceMultiVirtualFinset hL h2 m c n eta s)
    (fun t => (smoothHistoryWeight hL m c t).toReal)
    (fun j t => Pratt.wordOffset ((smoothHistoryWord hL m c t).take (s+j+1))) J

def sourceVirtualPairMarkTable {L : Finset ℕ} (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
    (m : ℕ) (c : Pratt.PrattFKLState L) (n eta : ℝ) (s J : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime) :
    ∀ e : orderedDistinctPrimeGrid T, Finset (Fin e.val.1 × Fin e.val.2) :=
  sourceFullPairClockMarks T hT (sourceMultiVirtualFinset hL h2 m c n eta s)
    (fun t => (smoothHistoryWeight hL m c t).toReal)
    (fun j t => Pratt.wordOffset ((smoothHistoryWord hL m c t).take (s+j+1))) J

/-- Uniform (n^{.05}) true mark totals; the tables and all their
time tests are now constructed directly from the actual low row. -/
theorem actual_virtual_full_mark_tables_energy (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : Finset ℕ) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (m : ℕ) (c : Pratt.PrattFKLState L) (T : Finset ℕ) (nk s J : ℕ)
      (hT : ∀ p ∈ T,p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      s+J ≤ m → (J:ℝ) ≤ 2*Real.log n →
      let un := sourceVirtualSingleMarkTable hL h2 m c n eta s J T (fun p hp => (hT p hp).1)
      let pn := sourceVirtualPairMarkTable hL h2 m c n eta s J T (fun p hp => (hT p hp).1)
      (∑ p : T,((un p).card:ℝ)/p.val) ≤ Real.exp ((5/100)*Real.log n) ∧
      (∑ e : orderedDistinctPrimeGrid T,((pn e).card:ℝ)/((e.val.1:ℝ)*e.val.2)) ≤
        Real.exp ((5/100)*Real.log n) := by
  filter_upwards [actual_multi_single_marked_all_clock_times eta hη,
    actual_multi_pair_marked_all_clock_times eta hη,eventually_ge_atTop (1:ℕ)] with n hS hP hn
  intro L hL h2 m c T nk s J hT hnk hlog hfit hJ un pn
  let G := sourceMultiVirtualFinset hL h2 m c n eta s
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hG : ∀ t ∈ G,SourceMultiContinuationBudget hL m c n eta s t :=
    fun t ht => (mem_sourceMultiVirtualFinset hL h2 m c n eta s hn0 t).mp ht
  exact ⟨hS L hL h2 m c G T nk s J hT hnk hlog hG hfit hJ,
    hP L hL h2 m c G T nk s J hT hnk hlog hG hfit hJ⟩

#print axioms actual_virtual_full_mark_tables_energy
end
end QuantitativePratt
