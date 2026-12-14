import Suite.PPTV15FormBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem entryMass_add_le (X Y : M) : entryMass (X+Y) ≤ entryMass X+entryMass Y := by
  unfold entryMass
  simp only [← Finset.sum_add_distrib,Matrix.add_apply]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _

theorem entryMass_real_smul (k : ℝ) (X : M) :
    entryMass ((k:ℂ)•X)= |k| * entryMass X := by
  simp only [entryMass,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Finset.mul_sum]

/-- The actual completion matrix is uniformly O(t⁻³), with an
explicit finite constant depending only on the three fixed matrices
and the integer multiplier. -/
theorem completion_entry_norm (P C0 C1 : M) (N : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    entryMass (C1 + ((t^3:ℝ):ℂ)•P + (((N:ℝ)/t^3:ℝ):ℂ)•C0) ≤
      (entryMass C1+entryMass P+(N:ℝ)*entryMass C0)/t^3 := by
  have hp : 0<t^3 := pow_pos ht _
  have ht3 : t^3≤1 := by simpa using pow_le_pow_left₀ ht.le ht1 3
  have hn : 0≤(N:ℝ)/t^3 := by positivity
  calc
    _ ≤ entryMass (C1 + ((t^3:ℝ):ℂ)•P) + entryMass ((((N:ℝ)/t^3:ℝ):ℂ)•C0) := entryMass_add_le _ _
    _ ≤ (entryMass C1 + entryMass (((t^3:ℝ):ℂ)•P)) + entryMass ((((N:ℝ)/t^3:ℝ):ℂ)•C0) := by
      exact add_le_add_right (entryMass_add_le _ _) _
    _ ≤ _ := by
      rw [entryMass_real_smul,entryMass_real_smul,abs_of_pos hp,abs_of_nonneg hn]
      apply (le_div_iff₀ hp).mpr
      have e : (N:ℝ)/t^3*entryMass C0*t^3=(N:ℝ)*entryMass C0 := by field_simp
      have ep : t^3*t^3≤1 := by nlinarith [mul_le_mul_of_nonneg_right ht3 hp.le]
      have x := mul_le_mul_of_nonneg_left ht3 (entryMass_nonneg C1)
      have y := mul_le_mul_of_nonneg_left ep (entryMass_nonneg P)
      rw [add_mul,add_mul,e]
      nlinarith

#print axioms completion_entry_norm
end
end LeanSuite.PPTSlot
