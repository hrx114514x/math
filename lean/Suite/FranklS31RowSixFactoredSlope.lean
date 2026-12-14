import Suite.FranklS31RowSixNorthSlope

namespace FranklS31RowSixFactoredSlope
open Set Real
open FranklS31Directed FranklS31CenteredDerivative
open FranklS31CenteredBox (dAE dPE dFeatureE)
open FranklS31RowSixCentered FranklS31RowSixCenteredStress
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31InsideFittedBand (tauE etaE centerQ kE)
open FranklS31TightRowOne (E C sq a0 V P m z energy M feat a0 add_real sub_real mul_real div_real
  neg_real one_real two_real zero_real rat_real A0_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

def fitWeight (q x y : E) : E := (a0 q-a0 y)/(a0 x-a0 y)

/-- The endpoint penalty terms of both original sites are combined with
the Gram term before any interval operations. No extremal bound on price is used. -/
def balanceCore (w x y : E) : E :=
  let Pxy := P (x*y)
  (-2*M*(V x-V y)+energy*(commonAST 5 true x-commonAST 5 false y)+
    etaE 5*m*(1/x-1/y)+2*((1-w)*(P (sq y)-Pxy)-w*(P (sq x)-Pxy)))

theorem balance_core_exact (ρ : ℕ→ℝ) (w x y : E) :
    (balanceCore w x y).real ρ=
      (siteAST 5 true x-siteAST 5 false y+
        (1-2*w)*(P (sq x)+P (sq y)-2*P (x*y))).real ρ := by
  unfold balanceCore siteAST
  simp only [add_real,sub_real,mul_real,div_real,neg_real,one_real,two_real,zero_real]
  ring

/-- Remove the common nonnegative factor before interval evaluation. -/
def dyCore (q x y : E) : E :=
  let w := fitWeight q x y
  let v := dAE y/(a0 x-a0 y)
  let df := feat x-feat y
  let f := feat y+w*df
  let dp := 2*(f-C (centerQ 5))/C 0.015095317+C (stripe 5).ξ
  let dgy := 2*(y*dPE (sq y)-x*dPE (x*y))
  FranklS31RowSixCenteredEval.dSiteE false y-v*balanceCore w x y+w*dgy+
    dp*(dFeatureE y-v*df)

theorem partial_y_factored (ρ : ℕ→ℝ) (q x y : E) :
    (FranklS31RowSixCenteredEval.partialE false q x y).real ρ =
      z.real ρ*(1-(fitWeight q x y).real ρ)*(dyCore q x y).real ρ := by
  unfold FranklS31RowSixCenteredEval.partialE dyCore
  simp only [Bool.false_eq_true,if_false,add_real,sub_real,mul_real,div_real,
    neg_real,one_real,two_real,zero_real,balance_core_exact,fitWeight]
  ring

def core : E := dyCore (.coord 0) (.coord 1) (.coord 2)

theorem RY_factored (q x y : ℝ) :
    RY.real (outerEnv q x y)=
      z.real rhoZero*(1-FranklS31TwoRateWeight.twoRateWeight q x y)*core.real (outerEnv q x y) := by
  rw [RY,partial_y_factored]
  have H : z.real (outerEnv q x y)=z.real rhoZero := rfl
  simp only [H,fitWeight,sub_real,div_real,A0_real,outerEnv,Expr.real,
    FranklS31TwoRateWeight.twoRateWeight,core]

theorem width_nonnegative {q x y : ℝ}
    (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1) (hq : q∈Ioc (0:ℝ) 1)
    (hxy : x<y) (hxq : x≤q) : 0≤1-FranklS31TwoRateWeight.twoRateWeight q x y := by
  have D : 0<A0 x-A0 y := sub_pos.mpr (A0_anti_Ioc hx hy hxy)
  rw [sub_nonneg,FranklS31TwoRateWeight.twoRateWeight,div_le_iff₀ D,one_mul]
  rcases lt_or_eq_of_le hxq with h | h
  · exact sub_le_sub_right (A0_anti_Ioc hx hq h).le _
  · rw [h]

/-- Sound derivative bound from the factored enclosure, with the exact mixed
raw score unchanged and the literal original branch checks still required. -/
theorem derivative_from_core {p : ℚ} {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (hxy : x<y)
    (hq : (p:ℝ)∈Ioc (0:ℝ) 1) (hxq : x≤(p:ℝ))
    (low : 0<lowBranch.real (outerEnv p x y))
    (high : 0<highBranch.real (outerEnv p x y))
    (cert : 0≤core.real (outerEnv p x y)) :
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y ∧
    0≤RY.real (outerEnv p x y) ∧ realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  have hxI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hyI : y∈Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
  have hD : A0 x≠A0 y := ne_of_gt (A0_anti_Ioc hxI hyI hxy)
  have HT := site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 5).real rhoZero) (m.real rhoZero)
    (commonConstrained ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero)) hy
    (commonConstrained_derivative ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero) hy)
  have J := pair_y_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
    (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.realSite false)
    (FranklS31RowSixCenteredEval.siteDerivative false) hx hy hD HT
  have hZ : 0≤z.real rhoZero := by rw [FranklS31InsideFittedBand.mass_eval]; positivity
  refine ⟨?_,?_,?_⟩
  · rw [RY,FranklS31RowSixCenteredEval.partial_eval]
    exact J.const_mul _
  · rw [RY_factored]
    exact mul_nonneg (mul_nonneg hZ (width_nonnegative hxI hyI hq hxy hxq)) cert
  · rw [←realScore_eval]
    have hy' : branchR (5:Fin 7) y<0 := by
      change 0<(-(tailBranch (5:Fin 7) (.coord 2))).real (outerEnv p x y) at high
      rw [neg_real] at high
      exact neg_pos.mp high
    exact scaled_row_six_is_actual p x y low.le hy'

/-- Local checker: it only encloses the factored derivative core and the two
original branch tests. It never evaluates a paid center or an X derivative. -/
def coreCheck (p a b c d : ℚ) : Bool :=
  let B := boxRegion p a b c d
  let D := core.intervalFast B
  let L := lowBranch.intervalFast B
  let H := highBranch.intervalFast B
  D.1 && L.1 && H.1 && decide (0≤D.2.lo ∧ 0<L.2.lo ∧ 0<H.2.lo)

theorem core_check_sound {p a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (qp : (p:ℝ)∈Ioc (0:ℝ) 1) (xq : (b:ℝ)≤p)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (ok : coreCheck p a b c d=true) :
    HasDerivAt (realScore p x) (RY.real (outerEnv p x y)) y ∧
    0≤RY.real (outerEnv p x y) ∧ realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  simp only [coreCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨hD,hL⟩,hH⟩,dpos,lpos,hpos⟩
  have B : ∀ i,(boxRegion p a b c d i).Holds (outerEnv p x y i) := by
    intro i
    rcases i with _|i
    · exact holds_point p
    rcases i with _|i
    · exact hx
    rcases i with _|i
    · exact hy
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  have D := (intervalFast_sound core _ _ B hD).1
  have L := (intervalFast_sound lowBranch _ _ B hL).1
  have H := (intervalFast_sound highBranch _ _ B hH).1
  have xy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hx.1,xy.trans (hy.2.trans_lt done)⟩
  have yI : y∈Ioo (0:ℝ) 1 := ⟨xI.1.trans xy,hy.2.trans_lt done⟩
  exact derivative_from_core xI yI xy qp (hx.2.trans xq)
    ((by exact_mod_cast lpos : (0:ℝ)<_).trans_le L)
    ((by exact_mod_cast hpos : (0:ℝ)<_).trans_le H)
    ((by exact_mod_cast dpos : (0:ℝ)≤_).trans D)


end
end FranklS31RowSixFactoredSlope
#print axioms FranklS31RowSixFactoredSlope.partial_y_factored
#print axioms FranklS31RowSixFactoredSlope.derivative_from_core
#print axioms FranklS31RowSixFactoredSlope.core_check_sound
