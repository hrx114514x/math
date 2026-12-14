import Suite.FranklS31RowSevenCentered

namespace FranklS31RowSevenSignedY
open Real Set FranklS31Directed FranklS31CenteredDerivative
open FranklS31RowSevenCentered
open FranklS31RowSevenCenteredEval (realSite siteDerivative)
open FranklS31RowSevenHotScore (scaled_row_seven_is_actual)
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31InsideFittedBand (tauE etaE kE centerQ)
open FranklS31TightRowOne (m M energy neg_real)
open FranklV22YZEarlyTangent (A0)
open FranklS31CenteredRectangle (membrane_secant)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def cell (up : Bool) (p a b c d : ℚ) : Bool :=
  let ρ := boxRegion p a b c d
  let D := RY.intervalFast ρ
  let X := lowBranch.intervalFast ρ
  let Y := highBranch.intervalFast ρ
  (D.1 && X.1 && Y.1) && decide (0<X.2.lo ∧ 0<Y.2.lo ∧ (if up then 0≤D.2.lo else D.2.hi≤0))

def cover (up : Bool) (p a b c d : ℚ) : ℕ→Bool
  | 0 => cell up p a b c d
  | n+1 =>
    if cell up p a b c d then true
    else if d-c≤b-a then cover up p a (mid a b) c d n && cover up p (mid a b) b c d n
    else cover up p a b c (mid c d) n && cover up p a b (mid c d) d n

private theorem envAt (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    ∀ i,(boxRegion p a b c d i).Holds (outerEnv p x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem localSlope {p : ℚ} {x y : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1) (xy : x<y) :
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y := by
  have A : A0 x≠A0 y :=
    ne_of_gt (A0_anti_Ioc ⟨X.1,X.2.le⟩ ⟨Y.1,Y.2.le⟩ xy)
  have H : HasDerivAt (realSite false) (siteDerivative false y) y :=
    site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 6).real rhoZero) (m.real rhoZero)
      (commonConstrained ((kE 6).real rhoZero) ((tauE 6).real rhoZero) (m.real rhoZero)) Y
      (commonConstrained_derivative ((kE 6).real rhoZero) ((tauE 6).real rhoZero) (m.real rhoZero) Y)
  have T := pair_y_derivative (realFixed p) (A0 p) 0.015095317
    ((stripe 6).ξ:ℝ) ((centerQ 6):ℝ) (realSite true) (realSite false) (siteDerivative false) X Y A H
  rw [RY,FranklS31RowSevenCenteredEval.partial_eval]
  exact T.const_mul _

private theorem cellEvidence {up : Bool} {p a b c d : ℚ} {x y : ℝ}
    (X : x∈Icc (a:ℝ) (b:ℝ)) (Y : y∈Icc (c:ℝ) (d:ℝ))
    (H : cell up p a b c d=true) :
    realScore p x y=actualPair (6:Fin 7) (p:ℝ) x y ∧
      (if up then 0≤RY.real (outerEnv p x y) else RY.real (outerEnv p x y)≤0) := by
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨okD,okX⟩,okY⟩,posX,posY,sign⟩ := H
  have E := envAt p X Y
  have DX := intervalFast_sound RY _ _ E okD
  have BX := intervalFast_sound lowBranch _ _ E okX
  have BY := intervalFast_sound highBranch _ _ E okY
  have xb : 0<branchR (6:Fin 7) x := (Rat.cast_pos.mpr posX).trans_le BX.1
  have yb : branchR (6:Fin 7) y<0 := by
    have J : 0< (-(tailBranch (6:Fin 7) (.coord 2))).real (outerEnv p x y) :=
      (Rat.cast_pos.mpr posY).trans_le BY.1
    rw [neg_real] at J
    exact neg_pos.mp J
  refine ⟨?_,?_⟩
  · rw [←realScore_eval]
    exact scaled_row_seven_is_actual p x y xb yb
  · cases up
    · exact DX.2.trans (Rat.cast_nonpos.mpr sign)
    · exact (Rat.cast_nonneg.mpr sign).trans DX.1

theorem cover_sound (n : ℕ) {up : Bool} {p a b c d : ℚ} {x y : ℝ}
    (X : x∈Icc (a:ℝ) (b:ℝ)) (Y : y∈Icc (c:ℝ) (d:ℝ))
    (H : cover up p a b c d n=true) :
    realScore p x y=actualPair (6:Fin 7) (p:ℝ) x y ∧
      (if up then 0≤RY.real (outerEnv p x y) else RY.real (outerEnv p x y)≤0) := by
  induction n generalizing a b c d with
  | zero => exact cellEvidence X Y H
  | succ n ih =>
    by_cases h : cell up p a b c d=true
    · exact cellEvidence X Y h
    · by_cases split : d-c≤b-a
      · simp only [cover,if_neg h,if_pos split,Bool.and_eq_true] at H
        rcases le_total x (mid a b:ℝ) with HL|HR
        · exact ih ⟨X.1,HL⟩ Y H.1
        · exact ih ⟨HR,X.2⟩ Y H.2
      · simp only [cover,if_neg h,if_neg split,Bool.and_eq_true] at H
        rcases le_total y (mid c d:ℝ) with HL|HR
        · exact ih X ⟨Y.1,HL⟩ H.1
        · exact ih X ⟨HR,Y.2⟩ H.2

theorem actual_endpoint_strip_of_signedY (n : ℕ) {up : Bool} {p a b c d : ℚ}
    {x y : ℝ} (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (X : x∈Icc (a:ℝ) (b:ℝ)) (Y : y∈Icc (c:ℝ) (d:ℝ))
    (H : cover up p a b c d n=true) :
    actualPair (6:Fin 7) (p:ℝ) x (if up then (c:ℝ) else (d:ℝ))≤
      actualPair (6:Fin 7) (p:ℝ) x y := by
  have A : x∈Ioo (0:ℝ) 1 :=
    ⟨apos.trans_le X.1, (X.2.trans_lt (sep.trans_le (Y.1.trans Y.2))).trans done⟩
  have V (v : ℝ) (vI : v∈Icc (c:ℝ) (d:ℝ)) : HasDerivAt (realScore p x) (RY.real (outerEnv p x v)) v :=
    localSlope A ⟨A.1.trans (X.2.trans_lt (sep.trans_le vI.1)),vI.2.trans_lt done⟩
      (X.2.trans_lt (sep.trans_le vI.1))
  let e : ℝ := if up then (c:ℝ) else (d:ℝ)
  have I : e∈Icc (c:ℝ) (d:ℝ) := by cases up <;> simp [e,Y.1.trans Y.2]
  obtain ⟨u,U,E⟩ := membrane_secant Y I V
  change actualPair (6:Fin 7) (p:ℝ) x e ≤ actualPair (6:Fin 7) (p:ℝ) x y
  rw [←(cover_sound n X I H).1,←(cover_sound n X Y H).1]
  have S := (cover_sound n X U H).2
  have P : 0≤RY.real (outerEnv p x u)*(y-e) := by
    cases up
    · exact mul_nonneg_of_nonpos_of_nonpos S (sub_nonpos.mpr Y.2)
    · exact mul_nonneg S (sub_nonneg.mpr Y.1)
  linarith only [E,P]

end
end FranklS31RowSevenSignedY
#print axioms FranklS31RowSevenSignedY.actual_endpoint_strip_of_signedY
