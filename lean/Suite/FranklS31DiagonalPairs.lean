import Suite.FranklS31SevenSingletonCore
import Suite.FranklS31TwoRateWeight
import Suite.FranklS31IntervalFast

namespace FranklS31DiagonalPairs
open Set Real
open FranklS31Directed FranklS31SevenSingleton
open FranklS31TightRowOne (E C sq ent a0 V m z energy M k0 hdelta charge feat P constantAtSourceMean entropyPrice)
open FranklS31AllOriginalRankDebits
open FranklS31OriginalDebitDifference

def lowerExpr (j : Fin 7) (q x y w : E) : E :=
  let S := stripe j
  let τ := C S.tau
  let η := C S.eta
  let k := k0-C (originalSeven j).κ
  let shift := 2*charge/(m*τ+(.sqrt (sq (m*τ)-charge)))
  let price := fun u : E =>
    let d := u-C ((S.fl+S.fh)/2)
    sq d/C 0.015095317+C S.ξ*d
  let fixed := (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq τ)-η-
    Expr.join (price (C S.fl)) (price (C S.fh))
  let site := fun r : E =>
    let u := Expr.sqrt (a0 (sq r)-k)
    let common := 2*τ*u+(Expr.meet 0 (hdelta-shift*u))/m
    (-2*M*V r-P (sq r)+energy*common+η*m/r)
  z*(fixed+site y+w*(site x-site y)+price (feat y+w*(feat x-feat y)))

def branchGap (j : Fin 7) (x : E) : E :=
  ent (sq x)-(k0-C (originalSeven j).κ)*sq x-sq (m*C (stripe j).tau)

def evalExpr (j : Fin 7) : E := lowerExpr j (.coord 0) (.coord 1) (.coord 2) (.coord 3)
def qRat (right : Bool) : ℚ := if right then 0.8556 else 0.85248
def diagBox (right : Bool) : ℕ→Box
  | 0 => Box.point (qRat right)
  | 1 => ⟨qRat right-0.00001,qRat right+0.00001⟩
  | 2 => ⟨qRat right-0.00001,qRat right+0.00001⟩
  | 3 => ⟨0,1⟩
  | _ => Box.point 0

def diagCheck (j : Fin 7) (right : Bool) : Bool :=
  let b := diagBox right
  let a := (evalExpr j).intervalFast b
  let x := (branchGap j (.coord 1)).intervalFast b
  let y := (branchGap j (.coord 2)).intervalFast b
  a.1 && decide (goal j≤a.2.lo) && x.1 && decide (0<x.2.lo) && y.1 && decide (0<y.2.lo)

theorem fourteen_boxes_checked (j : Fin 7) (right : Bool) : diagCheck j right=true := by
  revert j right
  native_decide

def env (q x y w : ℝ) : ℕ→ℝ
  | 0 => q | 1 => x | 2 => y | 3 => w | _ => 0

/-- Real branch verification and floor on both diagonal endpoint
neighborhoods. Uses no interval division by the pair entropy gap. -/
theorem verified_diag_conditional (j : Fin 7) (right : Bool)
    (checked : diagCheck j right=true) {x y w : ℝ}
    (hx : x∈Set.Icc ((qRat right:ℝ)-0.00001) ((qRat right:ℝ)+0.00001))
    (hy : y∈Set.Icc ((qRat right:ℝ)-0.00001) ((qRat right:ℝ)+0.00001))
    (hw : w∈Set.Icc (0:ℝ) 1) :
    let ρ := env (qRat right) x y w
    (goal j:ℝ)≤(evalExpr j).real ρ ∧
      0<(branchGap j (.coord 1)).real ρ ∧ 0<(branchGap j (.coord 2)).real ρ := by
  let ρ := env (qRat right) x y w
  have henv : ∀ i,(diagBox right i).Holds (ρ i) := by
    intro i
    rcases i with _|i
    · exact holds_point _
    rcases i with _|i
    · change ((qRat right-0.00001:ℚ):ℝ)≤x ∧ x≤((qRat right+0.00001:ℚ):ℝ)
      push_cast
      exact hx
    rcases i with _|i
    · change ((qRat right-0.00001:ℚ):ℝ)≤y ∧ y≤((qRat right+0.00001:ℚ):ℝ)
      push_cast
      exact hy
    rcases i with _|i
    · simpa [diagBox,ρ,env,Box.Holds] using hw
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  simp only [diagCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨hA,hN⟩,hX⟩,hXP⟩,hY⟩,hYP⟩ := checked
  have H := intervalFast_sound (evalExpr j) ρ (diagBox right) henv hA
  have X := intervalFast_sound (branchGap j (.coord 1)) ρ (diagBox right) henv hX
  have Y := intervalFast_sound (branchGap j (.coord 2)) ρ (diagBox right) henv hY
  refine ⟨((Rat.cast_le (K:=ℝ)).2 hN).trans H.1,?_ ,?_⟩
  · exact (by exact_mod_cast hXP : (0:ℝ)<_).trans_le X.1
  · exact (by exact_mod_cast hYP : (0:ℝ)<_).trans_le Y.1

/-- The original two-rate Gram term is nonnegative on this localized
pair. Add it to the directed lower form without assuming the feature
tile cap or a positive lower bound on the entropy separation. -/
theorem directed_diag_pair_net (j : Fin 7) (right : Bool) {x y w : ℝ}
    (hx₀ : x∈Set.Ioc (0:ℝ) 1) (hy₀ : y∈Set.Ioc (0:ℝ) 1)
    (hx : x∈Set.Icc ((qRat right:ℝ)-0.00001) ((qRat right:ℝ)+0.00001))
    (hy : y∈Set.Icc ((qRat right:ℝ)-0.00001) ((qRat right:ℝ)+0.00001))
    (hw : w∈Set.Icc (0:ℝ) 1) :
    -((stripe j).debitAllowance:ℝ)≤
      (evalExpr j).real (env (qRat right) x y w)+(0.6112:ℝ)^2*w*(1-w)*
        FranklS31ActualTileReduction.gram x y - exactDebit ((originalSeven j).κ:ℝ) := by
  have H := (verified_diag_conditional j right (fourteen_boxes_checked j right) hx hy hw).1
  unfold goal at H
  rw [Rat.cast_sub] at H
  have G := FranklS31TwoRateWeight.gram_pays_actual_feature_difference hx₀ hy₀
  have nn : (0:ℝ)≤FranklS31ActualTileReduction.gram x y :=
    (div_nonneg (sq_nonneg _) (by norm_num [FranklS31FeatureGram.s31HighN])).trans G
  have gg : (0:ℝ)≤(0.6112:ℝ)^2*w*(1-w)*FranklS31ActualTileReduction.gram x y :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hw.1) (sub_nonneg.mpr hw.2)) nn
  linarith only [H,gg,exact_seven_debit_upper j]

end FranklS31DiagonalPairs
#print axioms FranklS31DiagonalPairs.verified_diag_conditional
#print axioms FranklS31DiagonalPairs.directed_diag_pair_net
