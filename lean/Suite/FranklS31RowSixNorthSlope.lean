import Suite.FranklS31RowSixCentered
namespace FranklS31RowSixNorthSlope
open Set Real
open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31RowSixCentered FranklS31RowSixCenteredStress
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31FeatureGram FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31TwoRateWeight (pair_q_endpoint_floor rowPair)
open FranklS31InsideFittedBand (fixedE βE centerQ tauE etaE kE)
open FranklS31TightRowOne (E C m z M energy neg_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

private theorem box_env (p : ℚ) {a b c d : ℚ} {x y : ℝ}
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

private theorem siteY_diff_outer {v : ℝ} (hp : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (FranklS31RowSixCenteredEval.realSite false) (FranklS31RowSixCenteredEval.siteDerivative false v) v := by
  exact site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 5).real rhoZero) (m.real rhoZero)
    (commonConstrained ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero)) hp
    (commonConstrained_derivative ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero) hp)


private theorem realScore_actual (p : ℚ) (x y : ℝ)
    (X : 0<lowBranch.real (outerEnv p x y))
    (Y : 0<highBranch.real (outerEnv p x y)) :
    realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  rw [←realScore_eval]
  have hy : branchR (5:Fin 7) y<0 := by
    change 0<(-(tailBranch (5:Fin 7) (.coord 2))).real (outerEnv p x y) at Y
    rw [neg_real] at Y
    exact neg_pos.mp Y
  exact scaled_row_six_is_actual p x y X.le hy


def northCheck (p a b c d : ℚ) : Bool :=
  let env := boxRegion p a b c d
  let dy := RY.intervalFast env
  let lo := lowBranch.intervalFast env
  let hi := highBranch.intervalFast env
  dy.1 && lo.1 && hi.1 && decide (0≤dy.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo)

def northBoth (a b c d : ℚ) := northCheck 0.85248 a b c d && northCheck 0.8556 a b c d

def northSplit (a b c d : ℚ) : Nat→Bool
  | 0 => northBoth a b c d
  | n+1 => if northBoth a b c d then true
    else if d-c≤b-a then
      northSplit a (mid a b) c d n && northSplit (mid a b) b c d n
    else northSplit a b c (mid c d) n && northSplit a b (mid c d) d n

theorem derivative_checked (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (ok : northCheck p a b c d=true) :
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y ∧
    0≤RY.real (outerEnv p x y) ∧ realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  simp only [northCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨hd,hlo⟩,hhi⟩,dpos,lopos,hipos⟩
  have R := box_env p hx hy
  have D := (intervalFast_sound RY _ _ R hd).1
  have Lo := (intervalFast_sound lowBranch _ _ R hlo).1
  have Hi := (intervalFast_sound highBranch _ _ R hhi).1
  have slope : 0≤RY.real (outerEnv p x y) := (by exact_mod_cast dpos : (0:ℝ)≤_).trans D
  have L : 0<lowBranch.real (outerEnv p x y) := (by exact_mod_cast lopos : (0:ℝ)<_).trans_le Lo
  have H : 0<highBranch.real (outerEnv p x y) := (by exact_mod_cast hipos : (0:ℝ)<_).trans_le Hi
  have xy : x<y := lt_of_le_of_lt hx.2 (sep.trans_le hy.1)
  have xI : x∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hx.1,xy.trans (hy.2.trans_lt done)⟩
  have yI : y∈Ioo (0:ℝ) 1 := ⟨xI.1.trans xy,hy.2.trans_lt done⟩
  have hh : A0 x≠A0 y := ne_of_gt (A0_anti_Ioc ⟨xI.1,xI.2.le⟩ ⟨yI.1,yI.2.le⟩ xy)
  have Y := pair_y_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
    (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.realSite false)
    (FranklS31RowSixCenteredEval.siteDerivative false) xI yI hh (siteY_diff_outer yI)
  refine ⟨?_,slope,realScore_actual p x y L H⟩
  rw [RY,FranklS31RowSixCenteredEval.partial_eval]
  exact Y.const_mul _

private theorem bothDerivative {a b c d : ℚ} {x y : ℝ} (r : Bool)
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (ok : northBoth a b c d=true) :
    let p : ℚ := if r then 0.8556 else 0.85248
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y ∧
    0≤RY.real (outerEnv p x y) ∧ realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  simp only [northBoth,Bool.and_eq_true] at ok
  cases r
  · exact derivative_checked 0.85248 apos sep done hx hy ok.1
  · exact derivative_checked 0.8556 apos sep done hx hy ok.2

theorem split_sound (n : ℕ) {a b c d : ℚ} {x y : ℝ} (r : Bool)
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (ok : northSplit a b c d n=true) :
    let p : ℚ := if r then 0.8556 else 0.85248
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y ∧
    0≤RY.real (outerEnv p x y) ∧ realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact bothDerivative r apos sep done hx hy ok
  | succ n ih =>
    by_cases H : northBoth a b c d=true
    · exact bothDerivative r apos sep done hx hy H
    · by_cases hs : d-c≤b-a
      · simp only [northSplit,if_neg H,if_pos hs,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
      · simp only [northSplit,if_neg H,if_neg hs,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2

theorem north_of_face (n : Nat) {a b c d : ℚ} {x y q : ℝ} {floor : ℝ}
    (apos : (0:ℝ)<a) (hsep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556)
    (ok : northSplit a b c d n=true)
    (left : floor≤actualPair (5:Fin 7) 0.85248 x (c:ℝ))
    (right : floor≤actualPair (5:Fin 7) 0.8556 x (c:ℝ)) :
    floor≤actualPair (5:Fin 7) q x y := by
  have h0 : (c:ℝ)∈Icc (c:ℝ) (d:ℝ) := ⟨le_rfl,hy.1.trans hy.2⟩
  have shift (r : Bool) :
      let p : ℚ := if r then 0.8556 else 0.85248
      actualPair (5:Fin 7) (p:ℝ) x (c:ℝ)≤actualPair (5:Fin 7) (p:ℝ) x y := by
    let p : ℚ := if r then 0.8556 else 0.85248
    have D (v : ℝ) (hv : v∈Icc (c:ℝ) (d:ℝ)) :
      HasDerivAt (realScore p x) (RY.real (outerEnv p x v)) v ∧
      0≤RY.real (outerEnv p x v) ∧ realScore p x v=actualPair (5:Fin 7) (p:ℝ) x v :=
      split_sound n r apos hsep done hx hv ok
    obtain ⟨u,hu,E⟩ := membrane_secant hy h0 (fun v hv=>(D v hv).1)
    have J := mul_nonneg (D u hu).2.1 (sub_nonneg.mpr hy.1)
    change actualPair (5:Fin 7) (p:ℝ) x (c:ℝ)≤actualPair (5:Fin 7) (p:ℝ) x y
    rw [←(D (c:ℝ) h0).2.2,←(D y hy).2.2]
    linarith only [J,E]
  have L : floor≤actualPair (5:Fin 7) 0.85248 x y := left.trans (by simpa using shift false)
  have H : floor≤actualPair (5:Fin 7) 0.8556 x y := right.trans (by simpa using shift true)
  let Z := constR z
  have hz : 0<Z := by
    change 0<z.real (tailEnv 0)
    rw [FranklS31InsideFittedBand.mass_eval]
    norm_num
  let p (u : ℝ) := rowPair x y (constR (fixedE (5:Fin 7))) (constR βE)
    (actualSite (5:Fin 7) x) (actualSite (5:Fin 7) y) (centerQ (5:Fin 7)) (stripe (5:Fin 7)).ξ u
  have floorAt (u : ℝ) (h : floor≤actualPair (5:Fin 7) u x y) : floor/Z≤p u := by
    apply (div_le_iff₀ hz).2
    change floor≤Z*p u at h
    linarith only [h]
  have xy : x<y := hx.2.trans_lt (hsep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,xy.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans xy,hy.2.trans done.le⟩
  have G := pair_q_endpoint_floor xI yI xy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) hq (floorAt _ L) (floorAt _ H)
  have E := (div_le_iff₀ hz).1 G
  change floor≤Z*p q
  linarith only [E]

end
end FranklS31RowSixNorthSlope
#print axioms FranklS31RowSixNorthSlope.north_of_face
