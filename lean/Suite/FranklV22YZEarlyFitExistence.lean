import Suite.FranklV22YZEarlyRawTransfer
import Suite.FranklV22ShiftRatEntropy
import Mathlib.Topology.Order.IntermediateValue

namespace FranklV22YZEarlyFitExistence
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0 A0_derivative)

private theorem fit_roof_entropy : bitEntropy (0.91324:ℝ)<0.295 := by
  have H := FranklV22ShiftRatEntropy.bounded_h (0.91324:ℚ) (by native_decide)
  have T : (FranklV22ShiftRatEntropy.Hhi (0.91324:ℚ):ℝ)<((0.295:ℚ):ℝ) :=
    Rat.cast_lt.mpr (by native_decide)
  rw [Rat.cast_ofScientific] at T H
  rw [bitEntropy_eq_bin,← FranklV22ShiftLateScalar.h_eq_bin]
  exact H.2.trans_lt T

theorem actual_original_early_fit_exists {ι : Type*} [Fintype ι]
    (m : ℝ) (w x : ι→ℝ)
    (M0 : 0.6112≤m) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc 0 1) (hmean : ∑ i,w i*x i=m)
    (floor : 0.295≤∑ i,w i*bitEntropy (x i)) :
    ∃ q : ℝ, m≤q ∧ q≤0.91324 ∧ ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q := by
  let e := ∑ i,w i*bitEntropy (x i)
  let f := fun q : ℝ=>m*bitEntropy q/q
  have mp : 0<m := by linarith
  have m1 : m≤1 := by
    rw [←hmean,←hw1]
    exact Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (hw i) (hx i).2
  have J := FranklV10MaskedBase.bit_entropy_concave.le_map_sum (t:=Finset.univ) (w:=w)
    (p:=x) (fun i _=>hw i) hw1 (fun i _=>hx i)
  simp only [smul_eq_mul,hmean] at J
  have C : ContinuousOn f (Icc m 1) := by
    have E : Continuous bitEntropy := by
      rw [show bitEntropy=binEntropy from funext bitEntropy_eq_bin]
      exact Real.binEntropy_continuous
    exact (continuousOn_const.mul E.continuousOn).div continuousOn_id fun q hq=>ne_of_gt (mp.trans_le hq.1)
  have fm : f m=bitEntropy m := by dsimp [f]; field_simp [mp.ne'] <;> ring
  have f1 : f 1=0 := by simp [f,bitEntropy_eq_bin]
  have Y : e∈Icc (f 1) (f m) := by
    rw [f1,fm]
    exact ⟨(by norm_num : (0:ℝ)≤0.295).trans floor,J⟩
  obtain ⟨q,Q,E⟩ := intermediate_value_Icc' m1 C Y
  change f q=e at E
  have q0 : 0<q := mp.trans_le Q.1
  have HQ : 0.295≤bitEntropy q := by
    have N : 0≤bitEntropy q := by
      rw [bitEntropy_eq_bin]
      exact binEntropy_nonneg q0.le Q.2
    calc
      0.295≤e := floor
      _ = f q := E.symm
      _ = (m/q)*bitEntropy q := by unfold f; ring
      _ ≤ 1*bitEntropy q := mul_le_mul_of_nonneg_right ((div_le_iff₀ q0).2 (by simpa using Q.1)) N
      _ = bitEntropy q := one_mul _
  have hqroof : q≤0.91324 := by
    by_cases D : q≤0.91324
    · exact D
    · exfalso
      have H : (0.91324:ℝ)<q := lt_of_not_ge D
      have qHalf : (2:ℝ)⁻¹≤q := (by norm_num : (2:ℝ)⁻¹≤0.6112).trans (M0.trans Q.1)
      have B := binEntropy_strictAntiOn.antitoneOn
        (show (0.91324:ℝ)∈Icc ((2:ℝ)⁻¹) 1 from by norm_num)
        (show q∈Icc ((2:ℝ)⁻¹) 1 from ⟨qHalf,Q.2⟩) H.le
      have X := fit_roof_entropy
      rw [bitEntropy_eq_bin] at X HQ
      exact (not_lt_of_ge (HQ.trans B)) X
  exact ⟨q,Q.1,hqroof,E.symm⟩

end FranklV22YZEarlyFitExistence
#print axioms FranklV22YZEarlyFitExistence.actual_original_early_fit_exists
