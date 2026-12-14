import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
namespace PPTActivationSchmidt
noncomputable section
set_option maxHeartbeats 2500000

theorem parameterized_Raz_power_rank_cutoff (D : ℝ) (d : 1<D) (c : ℝ) (pos : 0<c) :
    ∃ η : ℝ, 0<η ∧ ∀ j : ℕ,0<j → ∀ s : ℝ, s≤Real.exp (-c*j) →
      (⌊((D^j)^η)⌋₊:ℝ)*s<1 := by
  let η := c/(2*Real.log D)
  have logp : 0<Real.log D := Real.log_pos d
  have hη : 0<η := div_pos pos (by positivity)
  refine ⟨η,hη,?_⟩
  intro j jp s cap
  have dp : 0<D := zero_lt_one.trans d
  have e : (D^j)^η=Real.exp (c*(j:ℝ)/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul dp.le,Real.rpow_def_of_pos dp]
    congr 1
    dsimp [η]
    field_simp [logp.ne']
    <;> ring
  have exit : (⌊((D^j)^η)⌋₊:ℝ)≤ (D^j)^η :=
    Nat.floor_le (Real.rpow_nonneg (pow_nonneg dp.le _) _)
  have hj : (0:ℝ)<j := by exact_mod_cast jp
  calc
    _ ≤ (⌊((D^j)^η)⌋₊:ℝ)*Real.exp (-c*j) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ ≤ (D^j)^η*Real.exp (-c*j) := mul_le_mul_of_nonneg_right exit (Real.exp_pos _).le
    _ = Real.exp (-c*(j:ℝ)/2) := by rw [e,←Real.exp_add]; congr 1; ring
    _ < 1 := by
      rw [←Real.exp_zero,Real.exp_lt_exp]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos pos) hj) (by norm_num)

theorem sqrt_Raz_noise_rates (c : ℝ) (pos : 0<c) (j : ℕ) (s : ℝ) (sp : 0<s)
    (cap : s≤Real.exp (-c*j)) :
    Real.sqrt s≤Real.exp (-c*j/2) ∧ Real.exp (c*j/2)≤(Real.sqrt s)⁻¹ := by
  have e : Real.sqrt (Real.exp (-c*j))=Real.exp (-c*j/2) := by
    have rr : Real.exp (-c*j)=(Real.exp (-c*j/2))^2 := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    rw [rr,Real.sqrt_sq (Real.exp_pos _).le]
  have q := (Real.sqrt_le_sqrt cap).trans_eq e
  refine ⟨q,?_⟩
  have n : (Real.exp (-c*j/2))⁻¹≤(Real.sqrt s)⁻¹ :=
    inv_le_inv₀ (Real.exp_pos _) (Real.sqrt_pos.2 sp) |>.mpr q
  convert n using 1
  rw [←Real.exp_neg]
  congr 1
  ring

#print axioms parameterized_Raz_power_rank_cutoff
#print axioms sqrt_Raz_noise_rates
end
end PPTActivationSchmidt
