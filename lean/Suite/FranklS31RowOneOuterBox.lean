import Suite.FranklS31CenteredFullQ
import Suite.FranklS31TailUniformTransfer

namespace FranklS31RowOneOuterBox
open Set Real
open FranklS31Directed FranklS31CenteredBox FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31TightRowOne (E C a0 stress fixed site commonLow commonHigh m z M k tau eta
  hdelta shiftD energy sub_real mul_real div_real add_real rat_real A0_real)
open FranklS31FeatureGram
open FranklV22YZEarlyTangent (A0)
open FranklS31ActualSmallTail
open FranklS31SevenSingleton FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31InsideFittedBand (mass_eval fixedE βE centerQ)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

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
  let midPt := stress.intervalFast (boxRegion p mx mx my my)
  let dX := DX.intervalFast ρ
  let dY := DY.intervalFast ρ
  let gh := hingeSafe.intervalFast ρ
  let rp := rootPositive.intervalFast ρ
  let lo := lowBranch.intervalFast ρ
  let hi := highBranch.intervalFast ρ
  midPt.1 && dX.1 && dY.1 && gh.1 && rp.1 && lo.1 && hi.1 &&
  decide (0<gh.2.lo ∧ 0<rp.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo ∧
    (0.0065:ℚ)≤midPt.2.lo-rad a b*max |dX.2.lo| |dX.2.hi|-rad c d*max |dY.2.lo| |dY.2.hi|)

def bothCheckedOuter (a b c d : ℚ) : Bool :=
  checkedOuter 0.8556 a b c d && checkedOuter 0.85248 a b c d

def adaptiveOuter (a b c d : ℚ) : ℕ→Bool
  | 0 => bothCheckedOuter a b c d
  | n+1 =>
    if bothCheckedOuter a b c d then true
    else if d-c≤b-a then
      adaptiveOuter a (mid a b) c d n && adaptiveOuter (mid a b) b c d n
    else adaptiveOuter a b c (mid c d) n && adaptiveOuter a b (mid c d) d n

open FranklS31TightRowOne (site commonLow commonHigh k0 sq entropyPrice constantAtSourceMean
  neg_real zero_real one_real two_real feat P)
open FranklS31InsideFittedBand (tauE etaE kE)
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklS31TwoRateWeight

def outerEnv (q x y : ℝ) : ℕ→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0

abbrev rhoZero : ℕ→ℝ := fun _=>0

def realScore (p : ℚ) (x y : ℝ) : ℝ :=
  z.real rhoZero*pairScore ((fixed (C p)).real rhoZero) (A0 p) 0.015095317 0.0099923 0.1035
    (realSite true) (realSite false) x y

theorem realScore_eval (p : ℚ) (x y : ℝ) :
    stress.real (outerEnv p x y)=realScore p x y := by
  rw [FranklS31TightRowOne.stress_matches_source_components]
  have X : (site (.coord 1) (commonLow (.coord 1))).real (outerEnv p x y)=realSite true x :=
    site_eval (outerEnv p x y) true (.coord 1)
  have Y : (site (.coord 2) (commonHigh (.coord 2))).real (outerEnv p x y)=realSite false y :=
    site_eval (outerEnv p x y) false (.coord 2)
  have eq : (fixed (.coord 0)).real (outerEnv p x y)=(fixed (C p)).real rhoZero := rfl
  have mz : z.real (outerEnv p x y)=z.real rhoZero := rfl
  simp only [X,Y,eq,mz,realScore,pairScore,outerEnv,Expr.real,weight,FranklS31FeatureGram.s31HighN]
  norm_num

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
    (hd : siteD (k.real rhoZero) u≠0)
    (hg : 0<extraGain (k.real rhoZero) (hdelta.real rhoZero) (shiftD.real rhoZero) u) :
    HasDerivAt (realSite true) (siteDerivative true u) u := by
  have H := site_derivative (M.real rhoZero) (energy.real rhoZero) (eta.real rhoZero) (m.real rhoZero)
    (commonFreeHinge (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero) (hdelta.real rhoZero)
      (shiftD.real rhoZero)) hp
    (commonFreeHinge_inactive_derivative (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero)
      (hdelta.real rhoZero) (shiftD.real rhoZero) hp hd hg)
  exact H

private theorem siteY_diff_outer {v : ℝ} (hp : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (realSite false) (siteDerivative false v) v := by
  exact site_derivative (M.real rhoZero) (energy.real rhoZero) (eta.real rhoZero) (m.real rhoZero)
    (commonConstrained (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero)) hp
    (commonConstrained_derivative (k.real rhoZero) (tau.real rhoZero) (m.real rhoZero) hp)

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
    (0.0065:ℝ)≤realScore p x y ∧
      0<lowBranch.real (outerEnv p x y) ∧ 0<highBranch.real (outerEnv p x y) := by
  let ρ := boxRegion p a b c d
  let dX := DX.intervalFast ρ
  let dY := DY.intervalFast ρ
  simp only [checkedOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hgh⟩,hrp⟩,hlo⟩,hhi⟩,
    ghpos,rppos,hlopos,hhipos,allbound⟩
  have absB (u v : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) (hv : v∈Icc (c:ℝ) (d:ℝ)) :
      HasDerivAt (fun s=>realScore p s v) (DX.real (outerEnv p u v)) u ∧
      HasDerivAt (realScore p u) (DY.real (outerEnv p u v)) v := by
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
    have PP' : 0<siteD (k.real rhoZero) u := PP
    have GP' : 0<extraGain (k.real rhoZero) (hdelta.real rhoZero) (shiftD.real rhoZero) u := GP
    have hs := siteX_diff_outer uI (ne_of_gt PP') GP'
    have ht := siteY_diff_outer vI
    have X := pair_x_derivative ((fixed (C p)).real rhoZero) (A0 p) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative true) uI vI hD hs
    have Y := pair_y_derivative ((fixed (C p)).real rhoZero) (A0 p) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative false) uI vI hD ht
    constructor
    · rw [DX,partial_eval]
      exact X.const_mul _
    · rw [DY,partial_eval]
      exact Y.const_mul _
  have xC := box_mid_inside hx
  have yC := box_mid_inside hy
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (realScore p)
    (fun u v=>DX.real (outerEnv p u v)) (fun u v=>DY.real (outerEnv p u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound DX _ _ (box_env p hu hy) hxok
  have YY := intervalFast_sound DY _ _ (box_env p xC hv) hyok
  have MM := intervalFast_sound stress _ _ (box_env p
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩)
    (show (mid c d:ℝ)∈Icc (mid c d:ℝ) (mid c d:ℝ) from ⟨le_rfl,le_rfl⟩)) hmid
  rw [realScore_eval] at MM
  have XP : |DX.real (outerEnv p u y)|≤((max |dX.2.lo| |dX.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer XX
  have YP : |DY.real (outerEnv p (mid a b) v)|≤((max |dY.2.lo| |dY.2.hi|:ℚ):ℝ) := by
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
  · rw [show (0.0065:ℝ)=13/2000 by norm_num]
    dsimp [dX,dY,ρ] at bx by'
    linarith only [he,HH,bx,by',MM.1]
  · exact (by exact_mod_cast hlopos : (0:ℝ)<_).trans_le BG₁.1
  · exact (by exact_mod_cast hhipos : (0:ℝ)<_).trans_le BG₂.1

private theorem realScore_actual (p : ℚ) (x y : ℝ)
    (hl : 0<lowBranch.real (outerEnv p x y))
    (hh : 0<highBranch.real (outerEnv p x y)) :
    realScore p x y=actualPair 0 (p:ℝ) x y := by
  have hx : 0<branchR 0 x := hl
  have hy : branchR 0 y<0 := by
    have H : 0< -branchR 0 y := by
      simpa only [lowBranch,highBranch,FranklS31TightRowOne.branchY,neg_real] using hh
    exact neg_pos.mp H
  have sx : (site (.coord 1) (commonLow (.coord 1))).real (outerEnv p x y)=actualSite 0 x := by
    rw [actualSite,if_pos hx.le]
    rfl
  have sy : (site (.coord 2) (commonHigh (.coord 2))).real (outerEnv p x y)=actualSite 0 y := by
    rw [actualSite,if_neg (not_le.mpr hy)]
    rfl
  have hc : centerQ (0:Fin 7)=(0.1035:ℚ) := by
    unfold centerQ
    change ((0.094:ℚ)+0.113)/2=0.1035
    norm_num
  have eh : FranklS31CenteredFullQ.fixedBase=fixedE (0:Fin 7) := by
    unfold FranklS31CenteredFullQ.fixedBase fixedE FranklS31InsideFittedBand.priceE
    rw [hc]
    rfl
  have f : (fixed (.coord 0)).real (outerEnv p x y)=constR (fixedE 0)+constR βE*A0 (p:ℝ) := by
    have H := FranklS31CenteredFullQ.fixed_eval p x y
    rw [eh] at H
    exact H
  have hξ : ((stripe (0:Fin 7)).ξ:ℝ)=0.0099923 := by
    change ((0.0099923:ℚ):ℝ)=0.0099923
    norm_num
  have hcenter : (centerQ (0:Fin 7):ℝ)=0.1035 := by rw [hc]; norm_num
  rw [←realScore_eval,FranklS31TightRowOne.stress_matches_source_components]
  unfold actualPair rowPair twoRateWeight
  dsimp only
  rw [f,sx,sy,hξ,hcenter]
  rfl

theorem bothCheckedOuter_actual_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556)
    (H : bothCheckedOuter a b c d=true) :
    -(0.0018:ℝ)≤actualPair 0 q x y-exactDebit 0.1329314 := by
  simp only [bothCheckedOuter,Bool.and_eq_true] at H
  obtain ⟨HL,hgxl,hgyl⟩ := checkedOuter_sound 0.85248 apos sep done hx hy H.2
  obtain ⟨HR,hgxr,hgyr⟩ := checkedOuter_sound 0.8556 apos sep done hx hy H.1
  rw [realScore_actual _ _ _ hgxl hgyl] at HL
  rw [realScore_actual _ _ _ hgxr hgyr] at HR
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (FranklS31TailNumerics.tailEnv 0); rw [mass_eval]; norm_num
  let C₁ := constR (fixedE (0:Fin 7))
  let β := constR βE
  let sx := actualSite 0 x
  let sy := actualSite 0 y
  let fc : ℝ := centerQ (0:Fin 7)
  let ξ : ℝ := (stripe (0:Fin 7)).ξ
  have floorAt (p : ℝ) (hp : (0.0065:ℝ)≤actualPair 0 p x y) :
      (0.0065:ℝ)/Z≤rowPair x y C₁ β sx sy fc ξ p := by
    apply (div_le_iff₀ hz).2
    change (0.0065:ℝ)≤Z*rowPair x y C₁ β sx sy fc ξ p at hp
    linarith only [hp]
  have hL := floorAt 0.85248 (by convert HL using 1 <;> norm_num)
  have hR := floorAt 0.8556 (by convert HR using 1 <;> norm_num)
  have xyp : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,xyp.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans xyp,hy.2.trans done.le⟩
  have LB := pair_q_endpoint_floor xI yI xyp (by constructor <;> norm_num)
    (by constructor <;> norm_num) hq hL hR
  have Hactual : (0.0065:ℝ)≤actualPair 0 q x y := by
    have h := (div_le_iff₀ hz).1 LB
    change (0.0065:ℝ)≤Z*rowPair x y C₁ β sx sy fc ξ q
    linarith only [h]
  have D := exact_seven_debit_upper (0:Fin 7)
  have K : (originalSeven (0:Fin 7)).κ=(0.1329314:ℚ) := rfl
  have U : (originalSeven (0:Fin 7)).upperDebit=(0.00830:ℚ) := rfl
  rw [K,U] at D
  norm_num at D ⊢
  linarith only [Hactual,D]

theorem checked_outer_new_subrectangle :
    bothCheckedOuter 0.75 0.7505 0.93 0.9305=true := by native_decide

theorem actual_row1_outside_wide_box_net {x y q : ℝ}
    (hx : x∈Icc (0.75:ℝ) 0.7505) (hy : y∈Icc (0.93:ℝ) 0.9305)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ)≤actualPair 0 q x y-exactDebit 0.1329314 := by
  have xx : x∈Icc ((0.75:ℚ):ℝ) ((0.7505:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.93:ℚ):ℝ) ((0.9305:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact bothCheckedOuter_actual_sound (by norm_num) (by norm_num) (by norm_num) xx yy hq
    checked_outer_new_subrectangle

end
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.checkedOuter_sound
#print axioms FranklS31RowOneOuterBox.bothCheckedOuter_actual_sound
#print axioms FranklS31RowOneOuterBox.actual_row1_outside_wide_box_net
