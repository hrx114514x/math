import Suite.PrattV40QuantitativeMarkedEnergy
import Suite.PrattV40QuantitativeResiduePhaseBridge
import Suite.PrattV40QuantitativePrimeFrequencyGrid

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem centered_nat_single_marked_character_energy {Ω : Type*} (W : Finset Ω)
    (p : ℕ) [NeZero p] (w : Ω → ℂ) (A : Ω → ℕ) :
    (((Finset.univ.filter (fun x => (1:ℝ)/(4*p) <
      ‖weightedCenteredSingle W p w (fun t => (A t:ZMod p)) x‖)).card : ℕ) : ℝ) /
      p ≤ 16 * (∑ a ∈ nonzeroResidueNumerators p,
        ‖∑ t ∈ W,w t*circlePhase (((a:ℝ)/p)*A t)‖^2) := by
  refine (one_time_single_marked_fraction W p w (fun t => (A t:ZMod p))).trans_eq ?_
  congr 1
  have h (a : ZMod p) (t : Ω) : ZMod.stdAddChar (a*(A t:ZMod p)) =
      circlePhase (((a.val:ℝ)/p)*A t) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact stdAddChar_nat_mul_circlePhase p a.val (A t)
  simp_rw [h]
  exact nonzero_zmod_numerators_sum p (fun a => ‖∑ t ∈ W,w t*circlePhase (((a:ℝ)/p)*A t)‖^2)

theorem centered_nat_pair_marked_character_energy {Ω : Type*} (W : Finset Ω)
    (p q : ℕ) [NeZero p] [NeZero q] (w : Ω → ℂ) (A B : Ω → ℕ) :
    (((Finset.univ.filter (fun x : ZMod p × ZMod q => (1:ℝ)/((p:ℝ)*q) <
      ‖weightedCenteredCross W p q w (fun t => (A t:ZMod p)) (fun t => (B t:ZMod q)) x.1 x.2‖)).card : ℕ) : ℝ) /
      ((p:ℝ)*q) ≤ ∑ a ∈ nonzeroResidueNumerators p, ∑ b ∈ nonzeroResidueNumerators q,
        ‖∑ t ∈ W,w t*circlePhase (((a:ℝ)/p)*A t + ((b:ℝ)/q)*B t)‖^2 := by
  refine (one_time_pair_marked_fraction W p q w (fun t => (A t:ZMod p))
    (fun t => (B t:ZMod q))).trans_eq ?_
  let g := fun a b : ℕ => ‖∑ t ∈ W,w t*circlePhase (((a:ℝ)/p)*A t + ((b:ℝ)/q)*B t)‖^2
  have h (a : ZMod p) (b : ZMod q) (t : Ω) :
      w t*ZMod.stdAddChar (a*(A t:ZMod p))*ZMod.stdAddChar (b*(B t:ZMod q)) =
        w t*circlePhase (((a.val:ℝ)/p)*A t + ((b.val:ℝ)/q)*B t) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
    rw [mul_assoc,stdAddChar_nat_mul_circlePhase,stdAddChar_nat_mul_circlePhase]
    unfold circlePhase
    rw [← unitPhase_add]
    congr 2
    ring
  have hh : (∑ z : ZMod p × ZMod q, if z.1 = 0 ∨ z.2 = 0 then 0 else
      ‖∑ t ∈ W, w t * ZMod.stdAddChar (z.1*(A t:ZMod p)) *
        ZMod.stdAddChar (z.2*(B t:ZMod q))‖^2) =
      ∑ a : ZMod p, ∑ b : ZMod q, if a = 0 ∨ b = 0 then 0 else g a.val b.val := by
    rw [Fintype.sum_prod_type]
    simp_rw [h]
    rfl
  rw [hh]
  have hb (a : ZMod p) :
      (∑ b : ZMod q, if a = 0 ∨ b = 0 then 0 else g a.val b.val) =
        if a = 0 then 0 else ∑ b ∈ nonzeroResidueNumerators q, g a.val b := by
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha,false_or,if_false]
      exact nonzero_zmod_numerators_sum q (g a.val)
  simp_rw [hb]
  exact nonzero_zmod_numerators_sum p (fun a => ∑ b ∈ nonzeroResidueNumerators q, g a b)

#print axioms centered_nat_single_marked_character_energy
#print axioms centered_nat_pair_marked_character_energy
end
end QuantitativePratt
