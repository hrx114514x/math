import Suite.PrattResumeEarlyBoundedProgressionRow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_early_scaled_integral_mono (σ A B L R : ℝ) (hσ : 0<σ)
    (hL : 0<L) (hLA : L≤A) (hAB : A≤B) (hBR : B≤R) :
    (∫ t : ℝ in A..B,t^(-σ-1))≤(∫ t : ℝ in L..R,t^(-σ-1)) := by
  rw [pratt_early_scaled_integral σ A B hσ (hL.trans_le hLA) hAB,
    pratt_early_scaled_integral σ L R hσ hL (hLA.trans (hAB.trans hBR))]
  have hE : -σ≤0 := by linarith
  exact div_le_div_of_nonneg_right (sub_le_sub
    (Real.rpow_le_rpow_of_nonpos hL hLA hE)
    (Real.rpow_le_rpow_of_nonpos (hL.trans_le (hLA.trans hAB)) hBR hE)) hσ.le

/-- The literal bounded-window output of hypothesis P: the exception set
is exactly the one from P; after finite Abel summation the main term
is the manuscript's scaled integral. -/
theorem pratt_early_literal_P_bounded_row (P : PrattProgressionP) (η R D σ : ℝ)
    (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) (hσ : 0<σ) :
    ∃ K : ℝ,0≤K ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤K*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ q, q.Prime → Q<q → q≤2*Q → q∉E → ∀ a n : ℕ,
          (q:ℝ)^(1+η)≤a → ((a+n:ℕ):ℝ)≤(q:ℝ)^R →
          let δ := K*Real.log q^(-(1/20:ℝ))
          (q:ℝ)*Real.log q^σ*prattEarlyProgressionWeighted q a n (fun y=>prattEarlyRowWeight σ y) ≤
            (1+δ)*(∫ t : ℝ in (1+η)..R,t^(-σ-1))+2*δ/Real.log q := by
  obtain ⟨K,hK,Q₀,hQ⟩ := P η R D hη hη1 hR hD
  refine ⟨K,hK,Q₀,?_⟩
  intro Q hN
  obtain ⟨E,hE,hCard,hGood⟩ := hQ Q hN
  refine ⟨E,hE,hCard,?_⟩
  intro q hq hqQ hq2 hqE a n hLow hUp δ
  have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)<q := by linarith
  have hu := Real.log_pos hqR
  have hqaR : (q:ℝ)≤a := by
    have H := Real.rpow_le_rpow_of_exponent_le hqR.le (show (1:ℝ)≤1+η by linarith)
    rw [Real.rpow_one] at H
    exact H.trans hLow
  have hqa : q≤a := by exact_mod_cast hqaR
  have hδ : 0≤δ := mul_nonneg hK (Real.rpow_nonneg hu.le _)
  have hErr (i : ℕ) (hi : i≤n) :
      |(prattProgressionPrimeCount (a+i) q:ℝ)-prattEarlyCountModel q (a+i)|≤
        δ*prattEarlyCountModel q (a+i) :=
    hGood q hq hqQ hq2 hqE (a+i)
      (hLow.trans (by exact_mod_cast Nat.le_add_right a i))
      ((by exact_mod_cast Nat.add_le_add_left hi a : ((a+i:ℕ):ℝ)≤(a+n:ℕ)).trans hUp)
  have hA : 1+η≤Real.log a/Real.log q := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hLow
    rw [Real.log_rpow hq0] at hh
    exact (le_div_iff₀ hu).mpr hh
  have hB : Real.log (a:ℝ)/Real.log q≤Real.log (a+n:ℕ)/Real.log q := by
    exact div_le_div_of_nonneg_right (Real.log_le_log (hq0.trans_le hqaR)
      (by exact_mod_cast Nat.le_add_right a n)) hu.le
  have hBR : Real.log (a+n:ℕ)/Real.log q≤R := by
    have hPos : (0:ℝ)<((a+n:ℕ):ℝ) := (hq0.trans_le hqaR).trans_le (by exact_mod_cast Nat.le_add_right a n)
    have hh := Real.log_le_log hPos hUp
    rw [Real.log_rpow hq0] at hh
    exact (div_le_iff₀ hu).mpr hh
  have HI := pratt_early_scaled_integral_mono σ _ _ _ _ hσ (by linarith) hA hB hBR
  exact (pratt_early_bounded_progression_row σ δ q a n hσ hδ hq.one_lt hqa hErr).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left HI (by positivity)) _)

#print axioms pratt_early_literal_P_bounded_row
end
end Pratt
