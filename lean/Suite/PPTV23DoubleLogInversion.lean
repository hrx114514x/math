import Suite.PPTV23QuantitativeDimension
import Mathlib.Algebra.Order.Floor.Semiring

namespace LeanSuite.PPTSlot

noncomputable def doubleLogScale : ℝ := Real.log (256:ℝ)
noncomputable def doubleLogOffset : ℝ := Real.log (136*Real.log 2)

theorem doubleLogScale_pos : 0<doubleLogScale := Real.log_pos (by norm_num [doubleLogScale])

theorem explicit_doubleLog_index_choice (d : ℕ)
    (hd : doubleLogOffset≤Real.log (Real.log (d:ℝ))) (d1 : 1<d) :
    ∃ m : ℕ, 2^(136*256^m)≤d ∧
      (Real.log (Real.log (d:ℝ))-doubleLogOffset)/doubleLogScale < (m:ℝ)+1 := by
  let x := (Real.log (Real.log (d:ℝ))-doubleLogOffset)/doubleLogScale
  let m := ⌊x⌋₊
  have x0 : 0≤x := div_nonneg (sub_nonneg.mpr hd) doubleLogScale_pos.le
  have lower : (m:ℝ)≤x := Nat.floor_le x0
  have upper : x<(m:ℝ)+1 := Nat.lt_floor_add_one x
  refine ⟨m,?_,upper⟩
  have e : Real.log (Real.log (d:ℝ)) ≥ doubleLogOffset+(m:ℝ)*doubleLogScale := by
    have h := (le_div_iff₀ doubleLogScale_pos).mp lower
    linarith
  have dR : (1:ℝ)<d := by exact_mod_cast d1
  have logd : 0<Real.log (d:ℝ) := Real.log_pos dR
  have b : (0:ℝ)<136*Real.log 2*(256:ℝ)^m := by have h := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have el : Real.log (136*Real.log 2*(256:ℝ)^m)=doubleLogOffset+(m:ℝ)*doubleLogScale := by
    rw [Real.log_mul (by have h := Real.log_pos (by norm_num : (1:ℝ)<2); positivity) (by positivity),
      Real.log_pow]
    rfl
  have le : 136*Real.log 2*(256:ℝ)^m≤Real.log (d:ℝ) :=
    Real.strictMonoOn_log.le_iff_le b logd |>.mp (el.symm ▸ e)
  have h2 : Real.log ((2:ℝ)^(136*256^m))≤Real.log (d:ℝ) := by
    rw [Real.log_pow]
    push_cast
    convert le using 1 <;> ring
  have p1 : (2:ℝ)^(136*256^m)∈Set.Ioi (0:ℝ) := by
    change 0<(2:ℝ)^(136*256^m)
    positivity
  have p2 : (d:ℝ)∈Set.Ioi (0:ℝ) := by
    change 0<(d:ℝ)
    linarith
  have hn : (2:ℝ)^(136*256^m)≤d := (Real.strictMonoOn_log.le_iff_le p1 p2).mp h2
  exact_mod_cast hn

#print axioms explicit_doubleLog_index_choice
end LeanSuite.PPTSlot
