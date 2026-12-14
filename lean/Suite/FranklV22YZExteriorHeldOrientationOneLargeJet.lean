import Suite.FranklV22YZExteriorHeldOrientationRates
import Suite.FranklV22YZExteriorHeldOrientationOneSwitch
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace FranklV22YZExteriorHistoricalSeed
open Real Set

noncomputable def heldOneLarge (n q p : ℝ) :=
  heldOrientationPhi q p+(n-1)*heldOrientationPhi q ((1-p)/(n-1))

noncomputable def heldOneLargeSlope (n q p : ℝ) :=
  (q-1)*(log p-log ((1-p)/(n-1)))+
    (log (1-p)-log (1-(1-p)/(n-1)))

theorem held_phi_deriv (q p : ℝ) (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (heldOrientationPhi q)
      ((q-1)*(log p+1)+(log (1-p)+1)) p := by
  have A := (hasDerivAt_mul_log P.1.ne').const_mul (q-1)
  have B := (hasDerivAt_mul_log (sub_pos.mpr P.2).ne').comp p
    ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p))
  have A' : HasDerivAt (fun z:ℝ=>(q-1)*(z*log z)) _ p := A
  convert A'.sub B using 1
  · funext z
    simp [heldOrientationPhi, Function.comp_def]
    ring
  · simp
    ring

theorem actual_held_one_large_deriv (n q p : ℝ) (N : 2≤n) (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (heldOneLarge n q) (heldOneLargeSlope n q p) p := by
  have N0 : 0<n-1 := by linarith
  have R : (1-p)/(n-1)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr P.2) N0,(div_lt_iff₀ N0).2 (by linarith [P.1])⟩
  have T := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).div_const (n-1)
  have B := ((held_phi_deriv q _ R).comp p T).const_mul (n-1)
  convert (held_phi_deriv q p P).add B using 1
  simp only [heldOneLargeSlope]
  field_simp
  ring

theorem actual_held_one_large_second_deriv (n q p : ℝ) (N : 2<n) (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (heldOneLargeSlope n q)
      (((q-1)*(n-2)-(n-q)*p)/(p*(1-p)*(n-2+p))) p := by
  have N0 : 0<n-1 := by linarith
  have P0 := P.1.ne'
  have P1 := (sub_pos.mpr P.2).ne'
  have R : (1-p)/(n-1)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr P.2) N0,(div_lt_iff₀ N0).2 (by linarith [P.1])⟩
  have T := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
  have U := T.div_const (n-1)
  have V := (hasDerivAt_const p (1:ℝ)).sub U
  have A := ((hasDerivAt_log P0).sub ((hasDerivAt_log R.1.ne').comp p U)).const_mul (q-1)
  have B := ((hasDerivAt_log P1).comp p T).sub ((hasDerivAt_log (sub_pos.mpr R.2).ne').comp p V)
  convert A.add B using 1
  have R0 : n-2+p≠0 := by linarith [P.1]
  have Z : 1-(1-p)/(n-1)=(n-2+p)/(n-1) := by field_simp; ring
  simp only [sub_zero, id_eq, zero_sub, Z]
  field_simp [P0,P1,N0.ne',R0]
  ring

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_held_one_large_second_deriv
