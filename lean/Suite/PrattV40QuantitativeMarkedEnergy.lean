import Suite.PrattV40QuantitativeCenteredParseval
import Suite.PrattV40QuantitativeThreshold

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem marked_fraction_of_energy {α : Type*} (X : Finset α) (f : α → ℂ)
    (K c E : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hE : K * (∑ x ∈ X, ‖f x‖^2) = E) :
    (((X.filter (fun x => c/K < ‖f x‖)).card : ℕ) : ℝ) / K ≤ E/c^2 := by
  classical
  have hh := marked_residue_threshold X (fun x => ‖f x‖) (c/K) (by positivity)
  simp only [abs_of_nonneg (norm_nonneg _)] at hh
  have ht := mul_le_mul_of_nonneg_left hh hK.le
  have hrew : K * (((X.filter (fun x => c/K < ‖f x‖)).card : ℕ) : ℝ) * (c/K)^2 =
    (((X.filter (fun x => c/K < ‖f x‖)).card : ℕ) : ℝ) / K * c^2 := by
    field_simp <;> ring
  apply (le_div_iff₀ (sq_pos_of_pos hc)).2
  rw [mul_assoc] at hrew
  rw [← hrew]
  exact ht.trans_eq hE

/-- One actual single residue test costs 16 times its nonzero
Fourier energy in marked proportion. -/
theorem one_time_single_marked_fraction {Ω : Type*} (W : Finset Ω)
    (p : ℕ) [NeZero p] (w : Ω → ℂ) (A : Ω → ZMod p) :
    (((Finset.univ.filter (fun x => (1:ℝ)/(4*p) < ‖weightedCenteredSingle W p w A x‖)).card : ℕ) : ℝ) /
      p ≤ 16 * ∑ a : ZMod p, if a = 0 then 0 else
        ‖∑ ω ∈ W, w ω * ZMod.stdAddChar (a*A ω)‖^2 := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have H := marked_fraction_of_energy Finset.univ (weightedCenteredSingle W p w A)
      (p : ℝ) (1/4) _ hp (by norm_num) (centered_single_parseval W p w A)
  have he : (1:ℝ)/(4*p) = (1/4)/p := by ring
  rw [he]
  convert H using 1 <;> ring

/-- One actual cross pair and time pair costs its nonzero two-frequency
Fourier energy in marked proportion. -/
theorem one_time_pair_marked_fraction {Ω : Type*} (W : Finset Ω)
    (p q : ℕ) [NeZero p] [NeZero q] (w : Ω → ℂ) (A : Ω → ZMod p) (B : Ω → ZMod q) :
    (((Finset.univ.filter (fun x : ZMod p × ZMod q =>
      (1:ℝ)/((p:ℝ)*q) < ‖weightedCenteredCross W p q w A B x.1 x.2‖)).card : ℕ) : ℝ) /
      ((p:ℝ)*q) ≤ ∑ a : ZMod p × ZMod q, if a.1 = 0 ∨ a.2 = 0 then 0 else
        ‖∑ ω ∈ W, w ω * ZMod.stdAddChar (a.1*A ω) * ZMod.stdAddChar (a.2*B ω)‖^2 := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have H := marked_fraction_of_energy Finset.univ
      (fun x : ZMod p × ZMod q => weightedCenteredCross W p q w A B x.1 x.2)
      ((p:ℝ)*q) 1 _ (mul_pos hp hq) (by norm_num)
      (by simpa only [Nat.cast_mul] using centered_cross_parseval W p q w A B)
  simpa using H

#print axioms marked_fraction_of_energy
#print axioms one_time_single_marked_fraction
#print axioms one_time_pair_marked_fraction
end
end QuantitativePratt
