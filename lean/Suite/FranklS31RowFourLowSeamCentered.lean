import Suite.FranklS31RowFourSeam
import Suite.FranklS31RowFourMixedCentered


namespace FranklS31RowFourLowSeamCentered
open Set Real
open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31CenteredBox (sqrtE)
open FranklS31RowFourActualMixedHotspot (mixedStress scaled_row_four_is_actual)
open FranklS31RowFourMixedCenteredEval (shiftE)
open FranklS31RowFourSeam
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31FeatureGram FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31ActualTileReduction (gram)
open FranklS31TwoRateWeight (pair_q_endpoint_floor rowPair)
open FranklS31InsideFittedBand (mass_eval fixedE βE centerQ priceE tauE etaE kE)
open FranklS31TightRowOne (E C a0 sq m z M energy hdelta sub_real mul_real div_real add_real rat_real A0_real
  neg_real zero_real one_real two_real feat P feature_real penalty_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option pp.maxSteps 1500

def RX : E := FranklS31RowFourMixedCenteredEval.partialE true (.coord 0) (.coord 1) (.coord 2)
def RY : E := FranklS31RowFourMixedCenteredEval.partialE false (.coord 0) (.coord 1) (.coord 2)
def hingeSafe : E := hdelta-shiftE*Expr.sqrt (a0 (sq (.coord 1))-kE 3)
def rootPositive : E := a0 (sq (.coord 1))-kE 3
def lowBranch : E := rootPositive
def highBranch : E := -(tailBranch 3 (.coord 2))

def boxRegion (p a b c d : ℚ) : ℕ→Box
  | 0 => Box.point p
  | 1 => ⟨a,b⟩
  | 2 => ⟨c,d⟩
  | _ => Box.point 0

def mid (a b : ℚ) := (a+b)/2
def rad (a b : ℚ) := (b-a)/2

def checkedOuter (p a b c d : ℚ) : Bool :=
  let ρ := boxRegion p a b c d
  let mx := mid a b
  let my := mid c d
  let midPt := mixedStress.intervalFast (boxRegion p mx mx my my)
  let dX := RX.intervalFast ρ
  let dY := RY.intervalFast ρ
  let gh := hingeSafe.intervalFast ρ
  let rp := rootPositive.intervalFast ρ
  let lo := lowBranch.intervalFast ρ
  let hi := highBranch.intervalFast ρ
  midPt.1 && dX.1 && dY.1 && gh.1 && rp.1 && lo.1 && hi.1 &&
  decide (0<gh.2.lo ∧ 0<rp.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo ∧
    (0.01672:ℚ)≤midPt.2.lo-rad a b*max |dX.2.lo| |dX.2.hi|-rad c d*max |dY.2.lo| |dY.2.hi|)

def bothCheckedOuter (a b c d : ℚ) : Bool :=
  checkedOuter 0.8556 a b c d && checkedOuter 0.85248 a b c d

def adaptiveOuter (a b c d : ℚ) : ℕ→Bool
  | 0 => bothCheckedOuter a b c d
  | n+1 =>
    if bothCheckedOuter a b c d then true
    else if d-c≤b-a then
      adaptiveOuter a (mid a b) c d n && adaptiveOuter (mid a b) b c d n
    else adaptiveOuter a b c (mid c d) n && adaptiveOuter a b (mid c d) d n


def outerEnv (q x y : ℝ) : ℕ→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0

abbrev rhoZero : ℕ→ℝ := fun _=>0

def realFixed (p : ℚ) : ℝ := constR (fixedE 3)+constR βE*A0 (p:ℝ)

def realScore (p : ℚ) (x y : ℝ) : ℝ :=
  z.real rhoZero*pairScore (realFixed p) (A0 (p:ℝ)) 0.015095317
    ((stripe 3).ξ:ℝ) ((centerQ 3):ℝ)
    (FranklS31RowFourMixedCenteredEval.realSite true) (FranklS31RowFourMixedCenteredEval.realSite false) x y

theorem realScore_eval (p : ℚ) (x y : ℝ) :
    mixedStress.real (outerEnv p x y)=realScore p x y := by
  have X : (siteAST 3 true (.coord 1)).real (outerEnv p x y)=FranklS31RowFourMixedCenteredEval.realSite true x :=
    FranklS31RowFourMixedCenteredEval.site_eval _ true _
  have Y : (siteAST 3 false (.coord 2)).real (outerEnv p x y)=FranklS31RowFourMixedCenteredEval.realSite false y :=
    FranklS31RowFourMixedCenteredEval.site_eval _ false _
  have Z : z.real (outerEnv p x y)=z.real rhoZero := rfl
  have F : (fixedE 3).real (outerEnv p x y)=constR (fixedE 3) := rfl
  have B : βE.real (outerEnv p x y)=constR βE := rfl
  unfold mixedStress realScore pairScore realFixed priceE reciprocalPoly
  simp only [add_real,sub_real,mul_real,div_real,zero_real,one_real,two_real,rat_real,A0_real,X,Y,
    outerEnv,Expr.real,weight,gram,feature_real,penalty_real,FranklS31TightRowOne.sq]
  rw [Z,F,B]
  norm_num [pow_two,s31HighN]
  <;> ring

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

private theorem abs_le_box_outer {u l h : ℝ} (hu : u∈Icc l h) :
    |u|≤max |l| |h| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans hu.1)
  · exact hu.2.trans ((le_abs_self h).trans (le_max_right |l| |h|))

private theorem siteX_diff_outer {u : ℝ} (hp : u∈Ioo (0:ℝ) 1)
    (hd : siteD ((kE 3).real rhoZero) u≠0)
    (hg : 0<extraGain ((kE 3).real rhoZero) (hdelta.real rhoZero) (shiftE.real rhoZero) u) :
    HasDerivAt (FranklS31RowFourMixedCenteredEval.realSite true) (FranklS31RowFourMixedCenteredEval.siteDerivative true u) u := by
  have H := site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 3).real rhoZero) (m.real rhoZero)
    (commonFreeHinge ((kE 3).real rhoZero) ((tauE 3).real rhoZero) (m.real rhoZero) (hdelta.real rhoZero)
      (shiftE.real rhoZero)) hp
    (commonFreeHinge_inactive_derivative ((kE 3).real rhoZero) ((tauE 3).real rhoZero) (m.real rhoZero)
      (hdelta.real rhoZero) (shiftE.real rhoZero) hp hd hg)
  exact H

private theorem siteY_diff_outer {v : ℝ} (hp : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (FranklS31RowFourMixedCenteredEval.realSite false) (FranklS31RowFourMixedCenteredEval.siteDerivative false v) v := by
  exact site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 3).real rhoZero) (m.real rhoZero)
    (commonConstrained ((kE 3).real rhoZero) ((tauE 3).real rhoZero) (m.real rhoZero)) hp
    (commonConstrained_derivative ((kE 3).real rhoZero) ((tauE 3).real rhoZero) (m.real rhoZero) hp)

private theorem in_box_slope {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    |x-(mid a b:ℝ)|≤(rad a b:ℝ) := by
  unfold mid rad
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

private theorem box_mid_inside {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
  unfold mid
  constructor <;> push_cast <;> linarith only [hx.1,hx.2]

theorem checkedOuter_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hc : checkedOuter p a b c d=true) :
    (0.01672:ℝ)≤realScore p x y ∧
      0<lowBranch.real (outerEnv p x y) ∧ 0<highBranch.real (outerEnv p x y) := by
  let ρ := boxRegion p a b c d
  let dX := RX.intervalFast ρ
  let dY := RY.intervalFast ρ
  simp only [checkedOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hgh⟩,hrp⟩,hlo⟩,hhi⟩,
    ghpos,rppos,hlopos,hhipos,allbound⟩
  have absB (u v : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) (hv : v∈Icc (c:ℝ) (d:ℝ)) :
      HasDerivAt (fun s=>realScore p s v) (RX.real (outerEnv p u v)) u ∧
      HasDerivAt (realScore p u) (RY.real (outerEnv p u v)) v := by
    have uv : u<v := lt_of_le_of_lt hu.2 (sep.trans_le hv.1)
    have uI : u∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hu.1,uv.trans (hv.2.trans_lt done)⟩
    have vI : v∈Ioo (0:ℝ) 1 := ⟨uI.1.trans uv,hv.2.trans_lt done⟩
    have hD : A0 u≠A0 v := ne_of_gt (A0_anti_Ioc ⟨uI.1,uI.2.le⟩ ⟨vI.1,vI.2.le⟩ uv)
    have RG := box_env p hu hv
    have G := intervalFast_sound hingeSafe _ _ RG hgh
    have P := intervalFast_sound rootPositive _ _ RG hrp
    have GP : 0<hingeSafe.real (outerEnv p u v) :=
      (by exact_mod_cast ghpos : (0:ℝ)<_).trans_le G.1
    have PP : 0<rootPositive.real (outerEnv p u v) :=
      (by exact_mod_cast rppos : (0:ℝ)<_).trans_le P.1
    simp only [rootPositive,sub_real,A0_real,FranklS31TightRowOne.sq,mul_real,Expr.real,outerEnv,rat_real] at PP
    simp only [hingeSafe,sub_real,mul_real,sqrtE,A0_real,FranklS31TightRowOne.sq,Expr.real,outerEnv,rat_real] at GP
    have PP' : 0<siteD ((kE 3).real rhoZero) u := PP
    have GP' : 0<extraGain ((kE 3).real rhoZero) (hdelta.real rhoZero) (shiftE.real rhoZero) u := GP
    have hs := siteX_diff_outer uI (ne_of_gt PP') GP'
    have ht := siteY_diff_outer vI
    have X := pair_x_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 3).ξ:ℝ) ((centerQ 3):ℝ)
      (FranklS31RowFourMixedCenteredEval.realSite true) (FranklS31RowFourMixedCenteredEval.realSite false) (FranklS31RowFourMixedCenteredEval.siteDerivative true) uI vI hD hs
    have Y := pair_y_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 3).ξ:ℝ) ((centerQ 3):ℝ)
      (FranklS31RowFourMixedCenteredEval.realSite true) (FranklS31RowFourMixedCenteredEval.realSite false) (FranklS31RowFourMixedCenteredEval.siteDerivative false) uI vI hD ht
    constructor
    · rw [RX,FranklS31RowFourMixedCenteredEval.partial_eval]
      exact X.const_mul _
    · rw [RY,FranklS31RowFourMixedCenteredEval.partial_eval]
      exact Y.const_mul _
  have xC := box_mid_inside hx
  have yC := box_mid_inside hy
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (realScore p)
    (fun u v=>RX.real (outerEnv p u v)) (fun u v=>RY.real (outerEnv p u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound RX _ _ (box_env p hu hy) hxok
  have YY := intervalFast_sound RY _ _ (box_env p xC hv) hyok
  have MM := intervalFast_sound mixedStress _ _ (box_env p
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩)
    (show (mid c d:ℝ)∈Icc (mid c d:ℝ) (mid c d:ℝ) from ⟨le_rfl,le_rfl⟩)) hmid
  rw [realScore_eval] at MM
  have XP : |RX.real (outerEnv p u y)|≤((max |dX.2.lo| |dX.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer XX
  have YP : |RY.real (outerEnv p (mid a b) v)|≤((max |dY.2.lo| |dY.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer YY
  have bound (v t B r : ℝ) (hv : |v|≤B) (ht : |t|≤r) : -(r*B)≤v*t := by
    have h := mul_le_mul hv ht (abs_nonneg _) ((abs_nonneg v).trans hv)
    rw [←abs_mul,mul_comm B] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  have HH := (Rat.cast_le (K:=ℝ)).2 allbound
  push_cast at HH
  have bx := bound _ _ _ _ XP (in_box_slope hx)
  have by' := bound _ _ _ _ YP (in_box_slope hy)
  simp only [Rat.cast_max,Rat.cast_abs] at bx by'
  norm_num at HH
  have BB := box_env p hx hy
  have BG₁ := intervalFast_sound lowBranch _ _ BB hlo
  have BG₂ := intervalFast_sound highBranch _ _ BB hhi
  refine ⟨?_,?_,?_⟩
  · rw [show (0.01672:ℝ)=1672/100000 by norm_num]
    dsimp [dX,dY,ρ] at bx by'
    linarith only [he,HH,bx,by',MM.1]
  · exact (by exact_mod_cast hlopos : (0:ℝ)<_).trans_le BG₁.1
  · exact (by exact_mod_cast hhipos : (0:ℝ)<_).trans_le BG₂.1

theorem both_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (roof : (0.8556:ℝ)≤c) (H : bothCheckedOuter a b c d=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  simp only [bothCheckedOuter,Bool.and_eq_true] at H
  obtain ⟨HL,X,Y⟩ := checkedOuter_sound 0.85248 apos sep done hx hy H.2
  obtain ⟨HR,X',Y'⟩ := checkedOuter_sound 0.8556 apos sep done hx hy H.1
  have xy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xi : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,xy.le.trans (hy.2.trans done.le)⟩
  have yi : y∈Ioc (0:ℝ) 1 := ⟨xi.1.trans xy,hy.2.trans done.le⟩
  have toReal (p : ℚ) (hp : (p:ℝ)∈Ioc (0:ℝ) 1) (hpY : (p:ℝ)≤y)
      (X : 0<lowBranch.real (outerEnv p x y)) (Y : 0<highBranch.real (outerEnv p x y)) :
      realScore p x y≤actualPair (3:Fin 7) (p:ℝ) x y := by
    simp only [lowBranch,rootPositive,sub_real,A0_real,FranklS31TightRowOne.sq,mul_real,Expr.real,outerEnv,rat_real] at X
    have hD : 0<siteD k4 x := X
    have hY : branchR (3:Fin 7) y<0 := by
      change 0<(-(tailBranch (3:Fin 7) (.coord 2))).real (outerEnv p x y) at Y
      rw [neg_real] at Y
      exact neg_pos.mp Y
    exact row_four_mixed_analytic_le_actual p x y xi yi hp xy hpY hD.le hY
  have HL := HL.trans (toReal 0.85248 (by norm_num [Set.mem_Ioc])
    ((by norm_num : ((0.85248:ℚ):ℝ)≤0.8556).trans (roof.trans hy.1)) X Y)
  have HR := HR.trans (toReal 0.8556 (by norm_num [Set.mem_Ioc])
    ((by norm_num : ((0.8556:ℚ):ℝ)≤0.8556).trans (roof.trans hy.1)) X' Y')
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (tailEnv 0); rw [FranklS31InsideFittedBand.mass_eval]; norm_num
  let p (u : ℝ) := rowPair x y (constR (fixedE (3:Fin 7))) (constR βE)
    (actualSite (3:Fin 7) x) (actualSite (3:Fin 7) y) (centerQ (3:Fin 7)) (stripe (3:Fin 7)).ξ u
  have floorAt (u : ℝ) (h : (0.01672:ℝ)≤actualPair (3:Fin 7) u x y) :
      (0.01672:ℝ)/Z≤p u := by
    apply (div_le_iff₀ hz).2
    change (0.01672:ℝ)≤Z*p u at h
    linarith only [h]
  have hL := floorAt 0.85248 (by convert HL using 1 <;> norm_num)
  have hR := floorAt 0.8556 (by convert HR using 1 <;> norm_num)
  have hxy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,hxy.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,hy.2.trans done.le⟩
  have L := pair_q_endpoint_floor xI yI hxy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) hq hL hR
  have S : (0.01672:ℝ)≤actualPair (3:Fin 7) q x y := by
    have E := (div_le_iff₀ hz).1 L
    change (0.01672:ℝ)≤Z*p q
    linarith only [E]
  linarith only [S,actual_row_four_debit_upper]

theorem adaptive_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (roof : (0.8556:ℝ)≤c) (ok : adaptiveOuter a b c d n=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact both_sound apos sep done hx hy hq roof ok
  | succ n ih =>
    by_cases H : bothCheckedOuter a b c d=true
    · exact both_sound apos sep done hx hy hq roof H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveOuter,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy roof ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy roof ok.2
      · simp only [adaptiveOuter,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ roof ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ (roof.trans M.1) ok.2



end
end FranklS31RowFourLowSeamCentered
#print axioms FranklS31RowFourLowSeamCentered.adaptive_sound

namespace FranklS31RowFourLowSeamCentered
open FranklS31Directed FranklS31ActualSmallTail FranklS31TailNumerics FranklS31OriginalDebitDifference Set
set_option maxRecDepth 16000

-- Use the actual unmodified selector test, not the root-positivity substitute.
def literalBranchSigns (a b : ℚ) : Bool :=
  let L := (tailBranch (3:Fin 7) (.coord 1)).intervalFast (boxRegion 0 a a 0 0)
  let U := (tailBranch (3:Fin 7) (.coord 1)).intervalFast (boxRegion 0 b b 0 0)
  L.1 && U.1 && decide (L.2.hi<0 ∧ 0<U.2.lo)

theorem literalBranchSigns_sound {a b : ℚ} (h : literalBranchSigns a b=true) :
    branchR (3:Fin 7) (a:ℝ)<0 ∧ 0<branchR (3:Fin 7) (b:ℝ) := by
  simp only [literalBranchSigns,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨L,U⟩,tL,tU⟩
  have zero : (0:ℝ)∈Icc ((0:ℚ):ℝ) ((0:ℚ):ℝ) := by simp
  have J := intervalFast_sound (tailBranch (3:Fin 7) (.coord 1)) _ _
    (box_env 0 (show (a:ℝ)∈Icc (a:ℝ) (a:ℝ) from ⟨le_rfl,le_rfl⟩) zero) L
  have K := intervalFast_sound (tailBranch (3:Fin 7) (.coord 1)) _ _
    (box_env 0 (show (b:ℝ)∈Icc (b:ℝ) (b:ℝ) from ⟨le_rfl,le_rfl⟩) zero) U
  exact ⟨J.2.trans_lt (Rat.cast_lt_zero.mpr tL), (Rat.cast_pos.mpr tU).trans_le K.1⟩

theorem cross_seam_cert :
    (adaptiveOuter 0.2145 0.2190 0.966 0.970 8 &&
      literalBranchSigns 0.2145 0.2190)=true := by native_decide

theorem actual_row_four_cross_seam_box {x y q : ℝ}
    (hx : x∈Icc (0.2145:ℝ) 0.2190) (hy : y∈Icc (0.966:ℝ) 0.970)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.2145:ℚ):ℝ) ((0.2190:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.966:ℚ):ℝ) ((0.970:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 8 (by norm_num) (by norm_num) (by norm_num) xx yy hq (by norm_num)
    (Bool.and_eq_true_iff.mp cross_seam_cert).1

theorem actual_canonical_branch_really_changes :
    branchR (3:Fin 7) (0.2145:ℝ)<0 ∧ 0<branchR (3:Fin 7) (0.2190:ℝ) := by
  have H := literalBranchSigns_sound (Bool.and_eq_true_iff.mp cross_seam_cert).2
  simpa only [show ((0.2145:ℚ):ℝ)=0.2145 by norm_num, show ((0.2190:ℚ):ℝ)=0.2190 by norm_num] using H

end FranklS31RowFourLowSeamCentered
#print axioms FranklS31RowFourLowSeamCentered.actual_row_four_cross_seam_box
#print axioms FranklS31RowFourLowSeamCentered.actual_canonical_branch_really_changes
