import Suite.FranklS31ActualCompactEndpointAssembly
import Suite.FranklS31IntervalFast

namespace FranklS31ActualClosedOneEdge
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly
open FranklS31InsideFittedBand (tauE etaE kE fixedE βE centerQ priceE)
open FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31TightRowOne (E C sq a0 V m z energy M feat P tailPoly rat_real
  add_real sub_real mul_real div_real neg_real zero_real one_real two_real A0_real V_real penalty_real feature_real)
open FranklS31TwoRateWeight (rowPair twoRateWeight)
open FranklS31ActualTileReduction (gram)
open FranklS31ActualFeatureSeries (pen rateFeature)
open FranklS31FeatureGram (s31HighN reciprocalPoly)
open FranklV22YZEarlyTangent (A0)

def pOne : E := M+C 0.87125-tailPoly 1

def fOne : E := V (C 0.91)

def branchOne (j : Fin 7) : E := -kE j-sq (m*tauE j)

def siteOne (j : Fin 7) : E :=
  -pOne+energy*((-kE j)/m+m*sq (tauE j))+etaE j*m

def edgeExpr (j : Fin 7) (right free : Bool) : E :=
  let x : E := .coord 0
  let q := a0 (C (qRat right))
  let w := q/a0 x
  z*(fixedE j+βE*q+w*siteAST j free x+(1-w)*siteOne j+
    w*(1-w)*(P (sq x)+pOne-2*P x)+priceE j (w*feat x+(1-w)*fOne))

private theorem A0_one_value : A0 (1:ℝ)=0 := by
  unfold A0
  rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,binEntropy_one,zero_div]

theorem pOne_value (ρ : Nat→ℝ) : pOne.real ρ=pen 1 := by
  have h := penalty_real (1:E) ρ
  rw [one_real] at h
  rw [←h]
  simp only [pOne,P,add_real,sub_real,mul_real,one_real,V_real]
  simp [FranklS31ActualFeatureSeries.V]

theorem fOne_value (ρ : Nat→ℝ) : fOne.real ρ=rateFeature 1 := by
  unfold fOne rateFeature
  rw [V_real,A0_one_value]
  have hp : (0:ℝ)<FranklS31ActualFeatureSeries.alpha := by norm_num [FranklS31ActualFeatureSeries.alpha]
  rw [mul_one,sub_zero,FranklS31ActualFeatureSeries.A0_eq_V hp]
  simp only [rat_real]
  rw [show ((0.91:ℚ):ℝ)=FranklS31ActualFeatureSeries.alpha by norm_num [FranklS31ActualFeatureSeries.alpha]]
  ring

theorem branchOne_value (j : Fin 7) :
    (branchOne j).real (tailEnv 0)=branchR j 1 := by
  rw [branchR_exact]
  simp only [branchOne,sub_real,neg_real,FranklS31TightRowOne.sq,mul_real,constR,binEntropy_one,mul_one,zero_sub,pow_two]

theorem siteOne_value (j : Fin 7) (x : ℝ) (h : branchR j 1<0) :
    (siteOne j).real (tailEnv x)=actualSite j 1 := by
  rw [actualSite,if_neg (not_le.mpr h),siteR_exact,commonR_exact]
  simp only [siteOne,add_real,sub_real,mul_real,div_real,neg_real,pOne_value,
    FranklS31TightRowOne.sq,if_neg Bool.false_ne_true,mul_one,one_mul,div_one,A0_one_value,zero_sub,pow_two]
  have hz : FranklS31ActualFeatureSeries.V (1:ℝ)=0 := by simp [FranklS31ActualFeatureSeries.V]
  rw [hz]
  simp only [mul_zero,zero_sub]
  rfl

theorem edgeExpr_value (j : Fin 7) (right free : Bool) (x : ℝ)
    (hx : siteR j free x=actualSite j x) (hy : branchR j 1<0) :
    (edgeExpr j right free).real (tailEnv x)=actualPair j (qRat right:ℝ) x 1 := by
  have Z : z.real (tailEnv x)=constR z := rfl
  have F : (fixedE j).real (tailEnv x)=constR (fixedE j) := rfl
  have B : βE.real (tailEnv x)=constR βE := rfl
  change (siteAST j free (.coord 0)).real (tailEnv x)=actualSite j x at hx
  unfold edgeExpr priceE
  simp only [mul_real,add_real,sub_real,div_real]
  rw [hx,siteOne_value j x hy,Z,F,B]
  unfold actualPair rowPair twoRateWeight gram s31HighN reciprocalPoly
  simp only [A0_one_value,sub_zero,mul_one,one_mul,pow_two,FranklS31TightRowOne.sq,mul_real,sub_real,add_real,div_real,
    one_real,two_real,rat_real,pOne_value,feature_real,penalty_real,A0_real,fOne_value,Expr.real,tailEnv]
  norm_num

def env (a b : ℚ) : Nat→Box
  | 0 => ⟨a,b⟩
  | _ => Box.point 0

def checkExpr (j : Fin 7) (right free : Bool) (a b : ℚ) : Bool :=
  let out := (edgeExpr j right free).intervalFast (env a b)
  out.1 && decide (goal j≤out.2.lo)

def checkCell (j : Fin 7) (right : Bool) (a b : ℚ) : Bool :=
  let branch := (tailBranch j (.coord 0)).intervalFast (env a b)
  if branch.1 && decide (0≤branch.2.lo) then checkExpr j right true a b
  else if branch.1 && decide (branch.2.hi<0) then checkExpr j right false a b
  else checkExpr j right true a b && checkExpr j right false a b

def checkBranchOne (j : Fin 7) : Bool :=
  let out := (branchOne j).intervalFast (fun _=>Box.point 0)
  out.1 && decide (out.2.hi<0)

def mid (a b : ℚ) := (a+b)/2

def checkEdge (j : Fin 7) (right : Bool) (a b : ℚ) : Nat→Bool
  | 0 => checkCell j right a b
  | n+1 => if checkCell j right a b then true else
    checkEdge j right a (mid a b) n && checkEdge j right (mid a b) b n

private theorem env_sound (a b : ℚ) {x : ℝ} (X : x∈Icc (a:ℝ) b) :
    ∀ i,(env a b i).Holds (tailEnv x i) := by
  intro i
  cases i
  · exact X
  · simpa only [env,tailEnv,Rat.cast_zero] using holds_point (0:ℚ)

theorem checkBranchOne_sound (j : Fin 7) (ok : checkBranchOne j=true) : branchR j 1<0 := by
  simp only [checkBranchOne,Bool.and_eq_true,decide_eq_true_eq] at ok
  have en (i : ℕ) : (Box.point 0).Holds (tailEnv 0 i) := by
    cases i <;> simpa only [tailEnv,Rat.cast_zero] using holds_point (0:ℚ)
  have h := (intervalFast_sound (branchOne j) (tailEnv 0) _ en ok.1).2
  rw [branchOne_value] at h
  exact h.trans_lt (Rat.cast_lt_zero.mpr ok.2)

theorem checkCell_sound (j : Fin 7) (right : Bool) {a b : ℚ} {x : ℝ}
    (X : x∈Icc (a:ℝ) b) (hy : branchR j 1<0)
    (ok : checkCell j right a b=true) : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
  let B := (tailBranch j (.coord 0)).intervalFast (env a b)
  have transfer (free : Bool) (S : siteR j free x=actualSite j x)
      (H : checkExpr j right free a b=true) : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
    simp only [checkExpr,Bool.and_eq_true,decide_eq_true_eq] at H
    have T := (intervalFast_sound (edgeExpr j right free) _ _ (env_sound a b X) H.1).1
    rw [edgeExpr_value j right free x S hy] at T
    exact (Rat.cast_le.mpr H.2).trans T
  change (if B.1 && decide (0≤B.2.lo) then checkExpr j right true a b
    else if B.1 && decide (B.2.hi<0) then checkExpr j right false a b
    else checkExpr j right true a b && checkExpr j right false a b)=true at ok
  split at ok
  · rename_i H
    simp only [Bool.and_eq_true,decide_eq_true_eq] at H
    have D : 0≤branchR j x :=
      (Rat.cast_nonneg.mpr H.2).trans (intervalFast_sound _ _ _ (env_sound a b X) H.1).1
    exact transfer true (by simp [actualSite,D]) ok
  · split at ok
    · rename_i H
      simp only [Bool.and_eq_true,decide_eq_true_eq] at H
      have D : branchR j x<0 :=
        (intervalFast_sound _ _ _ (env_sound a b X) H.1).2.trans_lt (Rat.cast_lt_zero.mpr H.2)
      exact transfer false (by simp [actualSite,not_le.mpr D]) ok
    · simp only [Bool.and_eq_true] at ok
      by_cases D : 0≤branchR j x
      · exact transfer true (by simp [actualSite,D]) ok.1
      · exact transfer false (by simp [actualSite,D]) ok.2

theorem checkEdge_sound (j : Fin 7) (right : Bool) (n : ℕ) {a b : ℚ} {x : ℝ}
    (X : x∈Icc (a:ℝ) b) (hy : checkBranchOne j=true) (ok : checkEdge j right a b n=true) :
    -loss j≤actualPair j (qRat right:ℝ) x 1-debit j := by
  have aux : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
    induction n generalizing a b with
    | zero => exact checkCell_sound j right X (checkBranchOne_sound j hy) ok
    | succ n ih =>
      by_cases H : checkCell j right a b=true
      · exact checkCell_sound j right X (checkBranchOne_sound j hy) H
      · simp only [checkEdge,if_neg H,Bool.and_eq_true] at ok
        rcases le_total x (mid a b:ℝ) with L|R
        · exact ih ⟨X.1,L⟩ ok.1
        · exact ih ⟨R,X.2⟩ ok.2
  unfold goal at aux
  rw [Rat.cast_sub] at aux
  have D := exact_seven_debit_upper j
  unfold loss debit
  linarith only [aux,D]

end FranklS31ActualClosedOneEdge
#print axioms FranklS31ActualClosedOneEdge.checkEdge_sound
