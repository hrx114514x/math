import Suite.FranklV22YZIntervals
import Suite.FranklV22YZClosedRateCell
import Suite.FranklV22YZPlaneDerivatives
namespace FranklV22YZAdaptiveSlope
open Set Real FranklV22ShiftEntropyConcave
open FranklV22YZBreakpoints FranklV22YZClosedRateCell FranklV22YZPlaneDerivatives
open FranklV22YZSecondTierBreakpoints FranklV22YZIntervals
def X (c : Cell) : QInterval := ⟨c.l,c.r⟩
def Q2 (c : Cell) : QInterval := ⟨c.l^2,c.r^2⟩
def E (c : Cell) : QInterval := ⟨hlo c.l c.r,hhi c.l c.r⟩
def F (c : Cell) : QInterval := ⟨c.l*c.nlo,c.r*c.nhi⟩
def G (c : Cell) : QInterval := ⟨c.glo,c.ghi⟩
def Z (c : Cell) : QInterval := ⟨c.zlo,c.zhi⟩
def LX (c : Cell) : QInterval := logQ (X c)
def LC (c : Cell) : QInterval := logQ (sub (point 1) (X c))
def LP (c : Cell) : QInterval := logQ (add (point 1) (X c))
def LQ (c : Cell) : QInterval := logQ (Q2 c)
def LQC (c : Cell) : QInterval := logQ (sub (point 1) (Q2 c))
def hPrime (c : Cell) : QInterval := sub (LC c) (LX c)
def slopeRange (c : Cell) (d : Coeff) : QInterval :=
  add (add (add (add (point d.lx) (mul (point d.e) (hPrime c)))
    (div (mul (point d.f) (add (E c) (mul (X c) (sub (LX c) (LP c))))) (F c)))
    (div (mul (mul (point d.g) (X c)) (sub (LQC c) (LQ c))) (G c)))
    (div (mul (point d.z) (sub (mul (sub (point 1) (X c)) (hPrime c)) (E c))) (mul (point 2) (Z c)))
def LogValid (a : QInterval) : Prop :=
    0<a.lo ∧ 0<a.hi ∧ 1≤FranklV22ShiftRatLog.normalized a.lo ∧ 1≤FranklV22ShiftRatLog.normalized a.hi
instance (a : QInterval) : Decidable (LogValid a) := by unfold LogValid; infer_instance
def SlopeValid (c : Cell) : Prop :=
    LogValid (X c) ∧ LogValid (sub (point 1) (X c)) ∧ LogValid (add (point 1) (X c)) ∧
    LogValid (Q2 c) ∧ LogValid (sub (point 1) (Q2 c)) ∧
    0<(F c).lo ∧ 0<(G c).lo ∧ 0<(Z c).lo
instance (c : Cell) : Decidable (SlopeValid c) := by unfold SlopeValid; infer_instance
private theorem certifiedLog {a : QInterval} {x : ℝ} (ha : Holds a x) (hb : LogValid a) :
    Holds (logQ a) (log x) := log_ok ha hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
theorem slope_interval_real (c : Cell) (d : Coeff) (hc : c.Valid) (hs : SlopeValid c)
    (x : ℝ) (hl : (c.l:ℝ)≤x) (hr : x≤(c.r:ℝ)) :
    Holds (slopeRange c d) (actualDerivative d x) := by
  obtain ⟨Ax,Ac,Ap,Aq,Aqc,Af,Ag,Az⟩ := hs
  obtain ⟨He,Hf,Hg,Hz⟩ := actual_cell_enclosure c hc x hl hr
  change Holds (E c) (h x) at He
  change Holds (F c) (f x) at Hf
  change Holds (G c) (g x) at Hg
  change Holds (Z c) (z x) at Hz
  have hxl : (0:ℝ)<(c.l:ℝ) := Rat.cast_pos.mpr Ax.1
  have hx0 := hxl.trans_le hl
  have hX : Holds (X c) x := ⟨hl,hr⟩
  have hO := sub_ok (point_ok 1) hX
  have hP := add_ok (point_ok 1) hX
  have hQ : Holds (Q2 c) (x^2) := by
    unfold Holds Q2
    push_cast
    exact ⟨pow_le_pow_left₀ hxl.le hl _,pow_le_pow_left₀ hx0.le hr _⟩
  have hQC := sub_ok (point_ok 1) hQ
  have hLX := certifiedLog hX Ax
  have hLC := certifiedLog hO Ac
  have hLP := certifiedLog hP Ap
  have hLQ := certifiedLog hQ Aq
  have hLQC := certifiedLog hQC Aqc
  have hpr := sub_ok hLC hLX
  have hhr := div_ok (mul_ok (point_ok d.f) (add_ok He (mul_ok hX (sub_ok hLX hLP)))) Hf Af
  have hgg := div_ok (mul_ok (mul_ok (point_ok d.g) hX) (sub_ok hLQC hLQ)) Hg Ag
  have Azh : 0 < (Z c).hi := by
    have H : (0:ℝ)<((Z c).hi:ℝ) := ((Rat.cast_pos.mpr Az).trans_le Hz.1).trans_le Hz.2
    exact Rat.cast_pos.mp H
  have hzz := div_ok (mul_ok (point_ok d.z) (sub_ok (mul_ok hO hpr) He))
    (mul_ok (point_ok 2) Hz) (show 0<(mul (point 2) (Z c)).lo by
      unfold mul point
      simp [mul_pos (by norm_num : (0:ℚ)<2) Az,mul_pos (by norm_num : (0:ℚ)<2) Azh])
  have H := add_ok (add_ok (add_ok (add_ok (point_ok d.lx) (mul_ok (point_ok d.e) hpr)) hhr) hgg) hzz
  unfold slopeRange actualDerivative
  rw [Real.log_div hx0.ne' (by linarith : 1+x≠0)]
  push_cast at H
  exact H
end FranklV22YZAdaptiveSlope
#print axioms FranklV22YZAdaptiveSlope.slope_interval_real
