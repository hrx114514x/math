import Suite.PrattResumeEulerFourErrors
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 4000000

def prattEulerWindowHolds (S : Finset ℕ) (n lo hi : ℕ) : Prop :=
  ∀ q∈S,∀ k∈Finset.Icc lo hi,phiActive n k q

def prattEulerFourErrorFraction (S : Finset ℕ) (n k₀ : ℕ) (T c β ε : ℝ) : ℝ :=
  ((prattEulerFourErrors S n k₀ T c β ε).card:ℝ)/(S.card:ℝ)

theorem pratt_euler_four_error_card (S : Finset ℕ) (n k₀ J K s t : ℕ)
    (T c β ε : ℝ) (hn : 0<n) (hT : 0<T) (hβ : 0≤β) (hε : 0<ε)
    (hScale : Real.log 2≤(ε/4)*T)
    (hJ : c-ε≤(J:ℝ)/T) (hK : Real.log (1+(K:ℝ))/T≤β+ε)
    (hs : (s:ℝ)/T≤c+ε) (ht : β-ε≤Real.log (1+(t:ℝ))/T) (hst : s≤t)
    (hWin : prattEulerWindowHolds S n s t)
    (hPeak : ∀ q∈S, Real.exp ((β-ε/4)*T)≤(prattEulerV n q k₀:ℝ)) :
    (prattEulerFourErrors S n k₀ T c β ε).card≤
      (prattEulerWindowLabels S n 0 J).card+(prattEulerWindowLabels S n K n).card+
      (prattEulerLargeLife S n (Real.exp ((β+ε/4)*T))).card := by
  have hSub := pratt_euler_four_errors_subset S n k₀ J K s t T c β ε hn hT hβ hε
      hScale hJ hK hs ht hst hWin hPeak
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- Conditional probability assembly for the actual four source
statistics, under arbitrary finite uniform input models (e.g. integers
or primes in a dyad). The window/sampling, peak, and three analytic
exception budgets are explicit, not consequences claimed here. -/
theorem pratt_euler_four_times_conditional_typical
    (Sample Exceptional S : ℕ→Finset ℕ) (k₀ J K s t : ℕ→ℕ)
    (T d : ℕ→ℝ) (c β ε : ℝ) (hβ : 0≤β) (hε : 0<ε)
    (hExc : Tendsto (fun Q : ℕ=>((Exceptional Q).card:ℝ)/((Sample Q).card:ℝ)) atTop (𝓝 0))
    (hD : Tendsto d atTop (𝓝 0))
    (hScale : ∀ᶠ Q : ℕ in atTop, (S Q).Nonempty ∧ 0<T Q ∧ Real.log 2≤(ε/4)*T Q ∧
      c-ε≤(J Q:ℝ)/(T Q) ∧ Real.log (1+(K Q:ℝ))/(T Q)≤β+ε ∧
      (s Q:ℝ)/(T Q)≤c+ε ∧ β-ε≤Real.log (1+(t Q:ℝ))/(T Q) ∧ s Q≤t Q)
    (hAnalytic : ∀ᶠ Q : ℕ in atTop, ∀ n∈Sample Q,n∉Exceptional Q→
      0<n ∧ prattEulerWindowHolds (S Q) n (s Q) (t Q) ∧
      (∀ q∈S Q, Real.exp ((β-ε/4)*T Q)≤(prattEulerV n q (k₀ Q):ℝ)) ∧
      (((prattEulerWindowLabels (S Q) n 0 (J Q)).card:ℝ)+
        ((prattEulerWindowLabels (S Q) n (K Q) n).card:ℝ)+
        ((prattEulerLargeLife (S Q) n (Real.exp ((β+ε/4)*T Q))).card:ℝ)) ≤
          d Q*((S Q).card:ℝ)) :
    ∀ η : ℝ,0<η→
      Tendsto (fun Q : ℕ=>(((Sample Q).filter (fun n=>
        ¬prattEulerWindowHolds (S Q) n (s Q) (t Q) ∨
        η<prattEulerFourErrorFraction (S Q) n (k₀ Q) (T Q) c β ε)).card:ℝ)/
        ((Sample Q).card:ℝ)) atTop (𝓝 0) := by
  intro η hη
  let F (Q : ℕ) := (Sample Q).filter (fun n=>
        ¬prattEulerWindowHolds (S Q) n (s Q) (t Q) ∨
        η<prattEulerFourErrorFraction (S Q) n (k₀ Q) (T Q) c β ε)
  let g (Q : ℕ) := ((F Q).card:ℝ)/((Sample Q).card:ℝ)
  change Tendsto g atTop (𝓝 0)
  have hBound : ∀ᶠ Q : ℕ in atTop,g Q≤((Exceptional Q).card:ℝ)/((Sample Q).card:ℝ) := by
    filter_upwards [hScale,hAnalytic,hD.eventually_lt_const hη] with Q hS hAn hE
    obtain ⟨hSP,hT,hSmall,hJ,hK,hs,ht,hst⟩ := hS
    have hc : (0:ℝ)<(S Q).card := by exact_mod_cast Finset.card_pos.mpr hSP
    have hSub : F Q⊆Exceptional Q := by
      intro n hn
      obtain ⟨hN,hFail⟩ := Finset.mem_filter.mp hn
      by_contra hNot
      obtain ⟨hN0,hWin,hPeak,hBudget⟩ := hAn n hN hNot
      have HB := pratt_euler_four_error_card (S Q) n (k₀ Q) (J Q) (K Q) (s Q) (t Q) (T Q) c β ε
        hN0 hT hβ hε hSmall hJ hK hs ht hst hWin hPeak
      have HBR : ((prattEulerFourErrors (S Q) n (k₀ Q) (T Q) c β ε).card:ℝ) ≤
          ((prattEulerWindowLabels (S Q) n 0 (J Q)).card:ℝ)+
          ((prattEulerWindowLabels (S Q) n (K Q) n).card:ℝ)+
          ((prattEulerLargeLife (S Q) n (Real.exp ((β+ε/4)*T Q))).card:ℝ) := by exact_mod_cast HB
      have HFrac : prattEulerFourErrorFraction (S Q) n (k₀ Q) (T Q) c β ε≤d Q :=
        (div_le_iff₀ hc).mpr (HBR.trans hBudget)
      exact hFail.elim (fun h=>h hWin) (fun h=>not_lt_of_ge (HFrac.trans hE.le) h)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExc
    (Eventually.of_forall (fun Q=>by unfold g; positivity)) hBound

#print axioms pratt_euler_four_times_conditional_typical
end
end Pratt
