import Suite.FranklS31RowFiveClosedTop
import Suite.FranklS31RowFiveCentered

namespace FranklS31RowFiveTopCentered
open Set Real FranklS31Directed
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31TwoRateWeight FranklS31FeatureGram
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31TightRowOne (E C m z energy M a0 ent P V feat tailPoly
  sub_real add_real mul_real div_real neg_real rat_real zero_real one_real two_real)
open FranklS31RowFiveNewActual (constrainedStress scaled_row_five_is_actual)
open FranklS31RowFourWide (R)
open FranklS31ClosedHighTail (complementaryBox)
open FranklS31RowFiveClosedTop (sqE closedPair closedR closedPair_eq closedBox closedBox_sound mid)
open FranklS31RowFiveCentered (dSite5 partial5 dx5 score5 score5_eval score5_partials)
open FranklS31CenteredBox (dAE dPE dFeatureE)
open FranklS31CenteredRectangle (membrane_secant)
open FranklS31RowOneOuterBox (rad)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option pp.maxSteps 160

def closedDXExpr (q x y l l₂ : E) : E :=
  let ay := (-y*y.ln+l)/y
  let ay₂ := (-sqE y*(sqE y).ln+l₂)/sqE y
  let py := (M+C 0.87125)*(1-l₂/sqE y)-sqE y*tailPoly (sqE y)
  let fy := a0 (C 0.91*y)-ay+(C 0.91).ln
  let cy := y*(ay₂-kE 4)/m+m*sqE (tauE 4)/y
  let sy := -2*M*(l/y)-py+energy*cy+etaE 4*m/y
  let denom := a0 x-ay
  let w := (a0 q-ay)/denom
  let wx := -w*dAE x/denom
  let wy := -(1-w)*dAE y/denom
  let sx := siteAST 4 false x
  let gx := feat x
  let gy := fy
  let g := P (FranklS31TightRowOne.sq x)+py-2*P (x*y)
  let f := gy+w*(gx-gy)
  let balance := sx-sy+(1-2*w)*g
  let dprice := 2*(f-C (centerQ 4))/C 0.015095317+C (stripe 4).ξ
  let dgx := 2*(x*dPE (FranklS31TightRowOne.sq x)-y*dPE (x*y))
  z*(w*dSite5 x+wx*balance+w*(1-w)*dgx+
      dprice*(w*dFeatureE x+wx*(gx-gy)))

def closedDX : E := closedDXExpr (.coord 0) (.coord 1) (.coord 2) (.coord 3) (.coord 4)

theorem closedDX_eq (q x y : ℝ) :
    closedDX.real (closedR q x y)=dx5.real (R q x y) := by
  open FranklS31TightRowOne in
  simp only [closedDX,closedDXExpr,dx5,partial5,closedR,R,dSite5,dAE,dPE,dFeatureE,
    FranklS31CenteredBox.dpPoly,siteAST,commonAST,Bool.false_eq_true,if_false,if_true,
    feat,P,V,a0,ent,sqE,FranklS31TightRowOne.sq,negMulLog,neg_mul,sub_eq_add_neg,zero_add,
    Expr.real,sub_real,add_real,mul_real,div_real,neg_real,rat_real,zero_real,one_real,two_real]
  <;> rfl

def checkedX (p a b c d : ℚ) : Bool :=
  let ρ := closedBox p a b c d
  let mx := mid a b
  let F := closedPair.intervalFast (closedBox p mx mx c d)
  let X := (tailBranch 4 (.coord 1)).intervalFast ρ
  let D := closedDX.intervalFast ρ
  (complementaryBox (1-d) (1-c)).1 && (complementaryBox (1-d*d) (1-c*c)).1 &&
    X.1 && D.1 && F.1 &&
    decide (X.2.hi<0 ∧ (0.02545:ℚ)≤F.2.lo-rad a b*max |D.2.lo| |D.2.hi|)

theorem checkedX_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c)
    (hc : (0.99:ℝ)≤c) (hd : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) (hy1 : y<1)
    (H : checkedX p a b c d=true) :
    (0.02545:ℝ)≤actualPair (4:Fin 7) (p:ℝ) x y := by
  simp only [checkedX,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with ⟨⟨⟨⟨⟨h₁,h₂⟩,hₓ⟩,hD⟩,hF⟩,hX,hL⟩
  have E (u : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) := closedBox_sound p hc hd hu hy h₁ h₂
  have X := (intervalFast_sound (tailBranch 4 (.coord 1)) _ _ (E x hx) hₓ).2
  have xN : branchR 4 x<0 := X.trans_lt (Rat.cast_lt_zero.mpr hX)
  have yN : branchR 4 y<0 :=
    (FranklS31ClosedHighTail.all_seven_actual_closed_high_tail 4 false ⟨hc.trans hy.1,hy.2.trans hd⟩).1
  have hmid : (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  have deriv (u : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) :
      HasDerivAt (fun t=>score5 p t y) (closedDX.real (closedR p u y)) u := by
    have uv : u<y := hu.2.trans_lt (sep.trans_le hy.1)
    have uI : u∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hu.1,uv.trans hy1⟩
    have yI : y∈Ioo (0:ℝ) 1 := ⟨uI.1.trans uv,hy1⟩
    have hNe : A0 u≠A0 y := ne_of_gt (A0_anti_Ioc ⟨uI.1,uI.2.le⟩ ⟨yI.1,yI.2.le⟩ uv)
    rw [closedDX_eq]
    exact (score5_partials p uI yI hNe).1
  obtain ⟨u,hu,id⟩ := membrane_secant hx hmid deriv
  have GG := intervalFast_sound closedDX _ _ (E u hu) hD
  have MM := (intervalFast_sound closedPair _ _ (closedBox_sound p hc hd
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩) hy h₁ h₂) hF).1
  rw [closedPair_eq,score5_eval] at MM
  have absD : |closedDX.real (closedR p u y)|≤
      ((max |(closedDX.intervalFast (closedBox p a b c d)).2.lo|
             |(closedDX.intervalFast (closedBox p a b c d)).2.hi| : ℚ):ℝ) := by
    simp only [Rat.cast_max,Rat.cast_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans GG.1),
      GG.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have absX : |x-(mid a b:ℝ)|≤(rad a b:ℝ) := by
    unfold mid rad
    push_cast
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have B := mul_le_mul absD absX (abs_nonneg _) ((abs_nonneg _).trans absD)
  rw [←abs_mul,mul_comm] at B
  have LB := (neg_le_neg B).trans (neg_abs_le _)
  have HL := (Rat.cast_le (K:=ℝ)).2 hL
  push_cast at HL
  rw [←scaled_row_five_is_actual _ _ _ xN yN,score5_eval]
  rw [show (0.02545:ℝ)=509/20000 by norm_num]
  norm_num at HL
  simp only [Rat.cast_max,Rat.cast_abs] at LB
  linarith only [LB,HL,MM,id]

def bothX (a b c d : ℚ) : Bool :=
  checkedX 0.85248 a b c d && checkedX 0.8556 a b c d

def adaptiveX (a b c d : ℚ) : ℕ→Bool
  | 0 => bothX a b c d
  | n+1 => if bothX a b c d then true else
    if d-c≤b-a then adaptiveX a (mid a b) c d n && adaptiveX (mid a b) b c d n
    else adaptiveX a b c (mid c d) n && adaptiveX a b (mid c d) d n

theorem bothX_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (hc : (0.99:ℝ)≤c) (done : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hy1 : y<1) (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : bothX a b c d=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  simp only [bothX,Bool.and_eq_true] at H
  have HL := checkedX_sound 0.85248 apos sep hc done hx hy hy1 H.1
  have HR := checkedX_sound 0.8556 apos sep hc done hx hy hy1 H.2
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (tailEnv 0); rw [FranklS31InsideFittedBand.mass_eval]; norm_num
  let p (u : ℝ) := rowPair x y (constR (fixedE (4:Fin 7))) (constR βE)
    (actualSite (4:Fin 7) x) (actualSite (4:Fin 7) y) (centerQ (4:Fin 7)) (stripe (4:Fin 7)).ξ u
  have floorAt (u : ℝ) (h : (0.02545:ℝ)≤actualPair (4:Fin 7) u x y) :
      (0.02545:ℝ)/Z≤p u := by
    apply (div_le_iff₀ hz).2
    change (0.02545:ℝ)≤Z*p u at h
    linarith only [h]
  have hL := floorAt 0.85248 (by convert HL using 1 <;> norm_num)
  have hR := floorAt 0.8556 (by convert HR using 1 <;> norm_num)
  have hxy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,hxy.le.trans (hy.2.trans done)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,hy.2.trans done⟩
  have L := pair_q_endpoint_floor xI yI hxy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) hq hL hR
  have S : (0.02545:ℝ)≤actualPair (4:Fin 7) q x y := by
    have E := (div_le_iff₀ hz).1 L
    change (0.02545:ℝ)≤Z*p q
    linarith only [E]
  have D := exact_seven_debit_upper (4:Fin 7)
  have K : (originalSeven (4:Fin 7)).κ=(0.2596373:ℚ) := rfl
  have U : (originalSeven (4:Fin 7)).upperDebit=(0.03245:ℚ) := rfl
  rw [K,U] at D
  norm_num at D ⊢
  linarith only [S,D]

theorem adaptiveX_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (hc : (0.99:ℝ)≤c) (done : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hy1 : y<1) (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : adaptiveX a b c d n=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact bothX_sound apos sep hc done hx hy hy1 hq ok
  | succ n ih =>
    by_cases H : bothX a b c d=true
    · exact bothX_sound apos sep hc done hx hy hy1 hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveX,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) hc done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep hc done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptiveX,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep hc (M.2.trans done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) (hc.trans M.1) done hx ⟨hr,hy.2⟩ ok.2


end
end FranklS31RowFiveTopCentered
#print axioms FranklS31RowFiveTopCentered.adaptiveX_sound
