import Suite.FranklS31RowFiveNewActual
import Suite.FranklS31CenteredBoxInterp
import Suite.FranklS31CenteredRectangle
import Suite.FranklS31RowOneOuterBox

namespace FranklS31RowFiveCentered
open Set Real
open FranklS31Directed FranklS31CenteredBox FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31RowFourWide (R)
open FranklS31RowFiveNewActual (env constrainedStress scaled_row_five_is_actual)
open FranklS31TightRowOne (E C a0 m z energy M feat P A0_real V_real penalty_real feature_real
  sub_real mul_real add_real div_real neg_real one_real two_real rat_real)
open FranklS31ActualTileReduction (gram)
open FranklS31FeatureGram (s31HighN reciprocalPoly)
open FranklV22YZEarlyTangent (A0)
open FranklS31OriginalDebitDifference
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option pp.maxSteps 140

def dSite5 (v : E) : E :=
  let d := a0 (FranklS31TightRowOne.sq v)-kE 4
  let ds := 2*v*dAE (FranklS31TightRowOne.sq v)
  let cp := (d+v*ds)/m-m*FranklS31TightRowOne.sq (tauE 4)/FranklS31TightRowOne.sq v
  (-2*M*dVE v-2*v*dPE (FranklS31TightRowOne.sq v)+energy*cp-etaE 4*m/FranklS31TightRowOne.sq v)

def partial5 (forX : Bool) (q x y : E) : E :=
  let denom := a0 x-a0 y
  let w := (a0 q-a0 y)/denom
  let wx := -w*dAE x/denom
  let wy := -(1-w)*dAE y/denom
  let sx := siteAST 4 false x
  let sy := siteAST 4 false y
  let gx := feat x
  let gy := feat y
  let g := P (FranklS31TightRowOne.sq x)+P (FranklS31TightRowOne.sq y)-2*P (x*y)
  let f := gy+w*(gx-gy)
  let balance := sx-sy+(1-2*w)*g
  let dprice := 2*(f-C (centerQ 4))/C 0.015095317+C (stripe 4).ξ
  let dgx := 2*(x*dPE (FranklS31TightRowOne.sq x)-y*dPE (x*y))
  let dgy := 2*(y*dPE (FranklS31TightRowOne.sq y)-x*dPE (x*y))
  if forX then
    z*(w*dSite5 x+wx*balance+w*(1-w)*dgx+
      dprice*(w*dFeatureE x+wx*(gx-gy)))
  else
    z*((1-w)*dSite5 y+wy*balance+w*(1-w)*dgy+
      dprice*((1-w)*dFeatureE y+wy*(gx-gy)))


noncomputable def slope5 (v : ℝ) :=
  let d := siteD (constR (kE 4)) v
  let ds := siteDs v
  let cp := (d+v*ds)/(constR m)-(constR m)*(constR (tauE 4))^2/v^2
  (-2*constR M*Vs v-2*v*penaltySlope (v*v)+constR energy*cp-constR (etaE 4)*constR m/v^2)

theorem site_slope5_eval (ρ : ℕ→ℝ) (v : E) :
    (dSite5 v).real ρ=slope5 (v.real ρ) := by
  simp only [dSite5,slope5,siteD,siteDs,FranklS31TightRowOne.sq,sub_real,mul_real,add_real,div_real,neg_real,
    two_real,dAE_real,dVE_real,dPE_real,A0_real,pow_two]
  rfl

theorem site5_derivative {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    HasDerivAt (siteR 4 false) (slope5 u) u := by
  have H := site_derivative (constR M) (constR energy) (constR (etaE 4)) (constR m)
    (commonConstrained (constR (kE 4)) (constR (tauE 4)) (constR m)) hu
    (commonConstrained_derivative (constR (kE 4)) (constR (tauE 4)) (constR m) hu)
  have e : siteR 4 false = fun t => -2*constR M*FranklS31ActualFeatureSeries.V t-
      FranklS31ActualFeatureSeries.pen (t*t)+constR energy*
      commonConstrained (constR (kE 4)) (constR (tauE 4)) (constR m) t+constR (etaE 4)*constR m/t := by
    funext t
    rw [siteR_exact,commonR_exact]
    rfl
  rw [e]
  exact H

theorem partial5_eval (ρ : ℕ→ℝ) (forX : Bool) (q x y : E) :
    (partial5 forX q x y).real ρ =
      constR z*(if forX then
        partialX (A0 (q.real ρ)) 0.015095317 (stripe 4).ξ (centerQ 4)
          (siteR 4 false) (siteR 4 false) slope5 (x.real ρ) (y.real ρ)
      else partialY (A0 (q.real ρ)) 0.015095317 (stripe 4).ξ (centerQ 4)
          (siteR 4 false) (siteR 4 false) slope5 (x.real ρ) (y.real ρ)) := by
  have evalSite (v : E) : (siteAST 4 false v).real ρ = siteR 4 false (v.real ρ) := by
    rw [siteR_exact,commonR_exact]
    simp only [siteAST,commonAST,Bool.false_eq_true,if_false,sub_real,mul_real,add_real,div_real,
      neg_real,two_real,V_real,penalty_real,A0_real,FranklS31TightRowOne.sq,pow_two]
    rfl
  have X := evalSite x
  have Y := evalSite y
  have Hz : z.real ρ=constR z := rfl
  cases forX <;>
    simp only [Bool.false_eq_true,if_false,if_true,partial5,partialX,partialY,weight,weightX,weightY,gram,
      add_real,sub_real,mul_real,div_real,neg_real,one_real,two_real,FranklS31TightRowOne.sq,A0_real,rat_real,
      feature_real,dAE_real,dPE_real,feature_deriv_eval,site_slope5_eval,penalty_real,X,Y,Hz]
  <;> norm_num
  <;> congr 1
  <;> ring
  <;> simp

def dx5 : E := partial5 true (.coord 0) (.coord 1) (.coord 2)
def dy5 : E := partial5 false (.coord 0) (.coord 1) (.coord 2)

noncomputable def score5 (q x y : ℝ) :=
  constR z*pairScore (constR (fixedE 4)+constR βE*A0 q) (A0 q) 0.015095317 (stripe 4).ξ (centerQ 4)
    (siteR 4 false) (siteR 4 false) x y

theorem score5_eval (q x y : ℝ) :
    constrainedStress.real (R q x y)=score5 q x y := by
  have X : (siteAST 4 false (.coord 1)).real (R q x y)=siteR 4 false x := rfl
  have Y : (siteAST 4 false (.coord 2)).real (R q x y)=siteR 4 false y := rfl
  have Z : z.real (R q x y)=constR z := rfl
  have F : (fixedE (4:Fin 7)).real (R q x y)=constR (fixedE (4:Fin 7)) := rfl
  have B : βE.real (R q x y)=constR βE := rfl
  unfold constrainedStress priceE score5 pairScore weight gram reciprocalPoly
  simp only [mul_real,sub_real,add_real,div_real]
  rw [X,Y,Z,F,B]
  simp only [mul_real,sub_real,add_real,div_real,rat_real,one_real,two_real,A0_real,Expr.real,
    penalty_real,feature_real,FranklS31TightRowOne.sq,R]
  norm_num [pow_two, s31HighN]
  <;> ring

theorem score5_partials (q : ℝ) {u v : ℝ} (uI : u∈Ioo (0:ℝ) 1)
    (vI : v∈Ioo (0:ℝ) 1) (hD : A0 u≠A0 v) :
    HasDerivAt (fun s=>score5 q s v) (dx5.real (R q u v)) u ∧
    HasDerivAt (score5 q u) (dy5.real (R q u v)) v := by
  have X := pair_x_derivative (constR (fixedE 4)+constR βE*A0 q) (A0 q) 0.015095317
    (stripe 4).ξ (centerQ 4) (siteR 4 false) (siteR 4 false) slope5 uI vI hD (site5_derivative uI)
  have Y := pair_y_derivative (constR (fixedE 4)+constR βE*A0 q) (A0 q) 0.015095317
    (stripe 4).ξ (centerQ 4) (siteR 4 false) (siteR 4 false) slope5 uI vI hD (site5_derivative vI)
  constructor
  · rw [dx5,partial5_eval]
    exact X.const_mul _
  · rw [dy5,partial5_eval]
    exact Y.const_mul _

end
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.score5_eval
#print axioms FranklS31RowFiveCentered.score5_partials
namespace FranklS31RowFiveCentered
open Set Real
open FranklS31Directed FranklS31CenteredRectangle FranklS31CenteredDerivative
open FranklS31RowFourWide (R)
open FranklS31RowFiveNewActual (env constrainedStress scaled_row_five_is_actual)
open FranklS31RowOneOuterBox (mid rad)
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31InsideFittedBand (fixedE βE centerQ)
open FranklS31TightRowOne (z)
open FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31TwoRateWeight FranklS31FeatureGram
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
def checkedCentered (p a b c d : ℚ) : Bool :=
  let ρ := env p a b c d
  let mx := mid a b
  let my := mid c d
  let midPt := constrainedStress.intervalFast (env p mx mx my my)
  let dX := dx5.intervalFast ρ
  let dY := dy5.intervalFast (env p mx mx c d)
  let lo := (tailBranch 4 (.coord 1)).intervalFast ρ
  let hi := (tailBranch 4 (.coord 2)).intervalFast ρ
  midPt.1 && dX.1 && dY.1 && lo.1 && hi.1 &&
  decide (lo.2.hi<0 ∧ hi.2.hi<0 ∧
    (0.02545:ℚ)≤midPt.2.lo-rad a b*max |dX.2.lo| |dX.2.hi|-rad c d*max |dY.2.lo| |dY.2.hi|)
def bothCentered (a b c d : ℚ) : Bool :=
  checkedCentered 0.85248 a b c d && checkedCentered 0.8556 a b c d
def adaptiveCentered (a b c d : ℚ) : ℕ→Bool
  | 0 => bothCentered a b c d
  | n+1 => if bothCentered a b c d then true else
    if d-c≤b-a then adaptiveCentered a (mid a b) c d n && adaptiveCentered (mid a b) b c d n
    else adaptiveCentered a b c (mid c d) n && adaptiveCentered a b (mid c d) d n

private theorem abs_le_box_outer {u l h : ℝ} (hu : u∈Icc l h) :
    |u|≤max |l| |h| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans hu.1)
  · exact hu.2.trans ((le_abs_self h).trans (le_max_right |l| |h|))

private theorem in_box_slope {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    |x-(mid a b:ℝ)|≤(rad a b:ℝ) := by
  unfold mid rad
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

private theorem box_mid_inside {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
  unfold mid
  constructor <;> push_cast <;> linarith only [hx.1,hx.2]

private theorem env_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    ∀ i, (env p a b c d i).Holds (R p x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

theorem checkedCentered_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hc : checkedCentered p a b c d=true) :
    (0.02545:ℝ)≤score5 p x y ∧
      branchR 4 x<0 ∧ branchR 4 y<0 := by
  let ρ := env p a b c d
  let dX := dx5.intervalFast ρ
  let dY := dy5.intervalFast (env p (mid a b) (mid a b) c d)
  simp only [checkedCentered,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hlo⟩,hhi⟩,hloneg,hhineg,allbound⟩
  have absB (u v : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) (hv : v∈Icc (c:ℝ) (d:ℝ)) :
      HasDerivAt (fun s=>score5 p s v) (dx5.real (R p u v)) u ∧
      HasDerivAt (score5 p u) (dy5.real (R p u v)) v := by
    have uv : u<v := lt_of_le_of_lt hu.2 (sep.trans_le hv.1)
    have uI : u∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hu.1,uv.trans (hv.2.trans_lt done)⟩
    have vI : v∈Ioo (0:ℝ) 1 := ⟨uI.1.trans uv,hv.2.trans_lt done⟩
    have hD : A0 u≠A0 v := ne_of_gt (A0_anti_Ioc ⟨uI.1,uI.2.le⟩ ⟨vI.1,vI.2.le⟩ uv)
    exact score5_partials p uI vI hD
  have xC := box_mid_inside hx
  have yC := box_mid_inside hy
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (score5 p)
    (fun u v=>dx5.real (R p u v)) (fun u v=>dy5.real (R p u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound dx5 _ _ (env_sound p hu hy) hxok
  have YY := intervalFast_sound dy5 _ _ (env_sound p
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩) hv) hyok
  have MM := intervalFast_sound constrainedStress _ _ (env_sound p
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩)
    (show (mid c d:ℝ)∈Icc (mid c d:ℝ) (mid c d:ℝ) from ⟨le_rfl,le_rfl⟩)) hmid
  rw [score5_eval] at MM
  have XP : |dx5.real (R p u y)|≤((max |dX.2.lo| |dX.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer XX
  have YP : |dy5.real (R p (mid a b) v)|≤((max |dY.2.lo| |dY.2.hi|:ℚ):ℝ) := by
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
  have BB := env_sound p hx hy
  have BG₁ := intervalFast_sound (tailBranch 4 (.coord 1)) _ _ BB hlo
  have BG₂ := intervalFast_sound (tailBranch 4 (.coord 2)) _ _ BB hhi
  refine ⟨?_,?_,?_⟩
  · rw [show (0.02545:ℝ)=509/20000 by norm_num]
    dsimp [dX,dY,ρ] at bx by'
    linarith only [he,HH,bx,by',MM.1]
  · exact BG₁.2.trans_lt (Rat.cast_lt_zero.mpr hloneg)
  · exact BG₂.2.trans_lt (Rat.cast_lt_zero.mpr hhineg)

theorem bothCentered_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : bothCentered a b c d=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  simp only [bothCentered,Bool.and_eq_true] at H
  obtain ⟨hl,hxl,hyl⟩ := checkedCentered_sound 0.85248 apos sep done hx hy H.1
  obtain ⟨hr,hxr,hyr⟩ := checkedCentered_sound 0.8556 apos sep done hx hy H.2
  have HL := hl.trans_eq ((score5_eval _ _ _).symm.trans (scaled_row_five_is_actual _ _ _ hxl hyl))
  have HR := hr.trans_eq ((score5_eval _ _ _).symm.trans (scaled_row_five_is_actual _ _ _ hxr hyr))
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
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,hxy.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,hy.2.trans done.le⟩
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

theorem adaptiveCentered_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : adaptiveCentered a b c d n=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact bothCentered_sound apos sep done hx hy hq ok
  | succ n ih =>
    by_cases H : bothCentered a b c d=true
    · exact bothCentered_sound apos sep done hx hy hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveCentered,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptiveCentered,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2


end
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.adaptiveCentered_sound
