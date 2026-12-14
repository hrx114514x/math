import Suite.FranklS31RowFourWide
import Suite.FranklS31TailTransfer

namespace FranklS31RowFourRegrouped
open Set
open FranklS31Directed FranklS31TightRowFour FranklS31RowFourWide
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31TwoRateWeight FranklS31OriginalDebitDifference FranklS31FeatureGram
open FranklS31ActualTileReduction (gram)
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31TightRowOne (E C sq m z hdelta charge sub_real add_real mul_real div_real rat_real zero_real one_real two_real A0_real penalty_real feature_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 13000

def sxE : E := siteAST 3 false (.coord 1)
def syE : E := siteAST 3 false (.coord 2)
def gE : E :=
  FranklS31TightRowOne.P (sq (.coord 1)) + FranklS31TightRowOne.P (sq (.coord 2))-
    2*FranklS31TightRowOne.P ((.coord 1)*(.coord 2))
def wE : E :=
  let aq := FranklS31TightRowOne.a0 (.coord 0)
  let ax := FranklS31TightRowOne.a0 (.coord 1)
  let ay := FranklS31TightRowOne.a0 (.coord 2)
  (aq-ay)/(ax-ay)

def regroupedStress : E :=
  z*(fixedE 3+βE*FranklS31TightRowOne.a0 (.coord 0)+syE+
    wE*(sxE-syE+(1-wE)*gE)-C 0.00000001)

private theorem row_four_price_lower (d : ℝ) :
    -(0.00000001:ℝ)≤d^2/(0.015095317:ℝ)+(-0.0000043)*d := by
  have h := sq_nonneg (d-(0.0000043:ℝ)*0.015095317/2)
  have H : -(0.00000001:ℝ)+0.0000043*d≤d^2/(0.015095317:ℝ) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<0.015095317)).2
    norm_num at h ⊢
    nlinarith only [h]
  linarith only [H]

theorem regroupedStress_le_actual (q x y : ℝ)
    (hx : branchR (3:Fin 7) x<0) (hy : branchR (3:Fin 7) y<0) :
    regroupedStress.real (R q x y)≤actualPair (3:Fin 7) q x y := by
  let w := twoRateWeight q x y
  let sx := actualSite (3:Fin 7) x
  let sy := actualSite (3:Fin 7) y
  let G := gram x y
  let Z := constR z
  let A := constR (fixedE (3:Fin 7))+constR βE*A0 q
  let d := w*FranklS31ActualFeatureSeries.rateFeature x+
    (1-w)*FranklS31ActualFeatureSeries.rateFeature y-(centerQ (3:Fin 7):ℝ)
  have LX : sxE.real (R q x y)=sx := by
    change (siteAST 3 false (.coord 1)).real (R q x y)=actualSite (3:Fin 7) x
    rw [actualSite,if_neg (not_le.mpr hx)]
    rfl
  have HY : syE.real (R q x y)=sy := by
    change (siteAST 3 false (.coord 2)).real (R q x y)=actualSite (3:Fin 7) y
    rw [actualSite,if_neg (not_le.mpr hy)]
    rfl
  have GE : gE.real (R q x y)=G := by
    unfold gE G gram
    simp only [mul_real,sub_real,add_real,rat_real,two_real,penalty_real,
      FranklS31TightRowOne.sq,Expr.real,R,pow_two]
  have W : wE.real (R q x y)=w := by
    unfold wE w twoRateWeight
    simp only [sub_real, div_real,A0_real, Expr.real,R]
  have hZ : 0≤Z := by change 0 ≤ z.real (tailEnv 0); rw [FranklS31InsideFittedBand.mass_eval]; norm_num
  have zE : z.real (R q x y)=Z := rfl
  have aE : (fixedE (3:Fin 7)).real (R q x y)=constR (fixedE (3:Fin 7)) := rfl
  have bE : βE.real (R q x y)=constR βE := rfl
  have CC : (C 0.00000001).real (R q x y)=(0.00000001:ℝ) := by
    rw [rat_real]; norm_num
  have regs : regroupedStress.real (R q x y)=Z*(A+sy+w*(sx-sy+(1-w)*G)-0.00000001) := by
    unfold regroupedStress A
    simp only [mul_real,sub_real,add_real,one_real,LX,HY,GE,W,zE,aE,bE,CC,A0_real,Expr.real,R]
  have ξ : ((stripe (3:Fin 7)).ξ:ℝ)=-0.0000043 := by
    change ((-0.0000043:ℚ):ℝ)=-0.0000043
    norm_num
  have source : actualPair (3:Fin 7) q x y =
      Z*(A+w*sx+(1-w)*sy+w*(1-w)*G+(d^2/0.015095317-0.0000043*d)) := by
    unfold actualPair rowPair
    rw [ξ]
    unfold reciprocalPoly
    norm_num only [s31HighN]
    unfold Z A w sx sy G d
    ring
  rw [regs,source]
  apply mul_le_mul_of_nonneg_left _ hZ
  linarith only [row_four_price_lower d,
    show sy + w*(sx-sy+(1-w)*G) =
      w*sx+(1-w)*sy+w*(1-w)*G by ring]

#print axioms regroupedStress_le_actual

def env (q a b c d : ℚ) : ℕ→Box
  | 0 => Box.point q
  | 1 => ⟨a,b⟩
  | 2 => ⟨c,d⟩
  | _ => Box.point 0

def checked (q a b c d : ℚ) : Bool :=
  let f := regroupedStress.intervalFast (env q a b c d)
  let x := (tailBranch (3:Fin 7) (.coord 1)).intervalFast (env q a b c d)
  let y := (tailBranch (3:Fin 7) (.coord 2)).intervalFast (env q a b c d)
  (f.1 && x.1 && y.1) && decide ((0.01672:ℚ)≤f.2.lo ∧ x.2.hi<0 ∧ y.2.hi<0)

def both (a b c d : ℚ) : Bool :=
  checked 0.85248 a b c d && checked 0.8556 a b c d

def mid (a b : ℚ) : ℚ := (a+b)/2

def adaptive (a b c d : ℚ) : ℕ→Bool
  | 0 => both a b c d
  | n+1 => if both a b c d then true else
    if d-c≤b-a then adaptive a (mid a b) c d n && adaptive (mid a b) b c d n
    else adaptive a b c (mid c d) n && adaptive a b (mid c d) d n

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

theorem checked_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (H : checked p a b c d=true) :
    (0.01672:ℝ)≤actualPair (3:Fin 7) (p:ℝ) x y := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with ⟨⟨⟨hf,hxok⟩,hyok⟩,hfloor,hxlo,hyhi⟩
  have E := env_sound p hx hy
  have hf' := (intervalFast_sound regroupedStress _ _ E hf).1
  have hx' := (intervalFast_sound (tailBranch (3:Fin 7) (.coord 1)) _ _ E hxok).2
  have hy' := (intervalFast_sound (tailBranch (3:Fin 7) (.coord 2)) _ _ E hyok).2
  have X : branchR (3:Fin 7) x<0 := by
    change (tailBranch (3:Fin 7) (.coord 1)).real (R p x y)<0
    exact hx'.trans_lt (Rat.cast_lt_zero.mpr hxlo)
  have Y : branchR (3:Fin 7) y<0 := by
    change (tailBranch (3:Fin 7) (.coord 2)).real (R p x y)<0
    exact hy'.trans_lt (Rat.cast_lt_zero.mpr hyhi)
  have A := (Rat.cast_le (K:=ℝ)).2 hfloor
  norm_num at A ⊢
  exact (A.trans hf').trans (regroupedStress_le_actual p x y X Y)

theorem both_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : both a b c d=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  simp only [both,Bool.and_eq_true] at H
  have HL := checked_sound 0.85248 hx hy H.1
  have HR := checked_sound 0.8556 hx hy H.2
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
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : adaptive a b c d n=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact both_sound apos sep done hx hy hq ok
  | succ n ih =>
    by_cases H : both a b c d=true
    · exact both_sound apos sep done hx hy hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptive,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptive,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2


theorem substantial_certificate :
    adaptive 0.0607 0.0657 0.9667 0.9737 8=true := by native_decide

theorem actual_row_four_regrouped_wider_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.0607:ℝ) 0.0657) (hy : y∈Icc (0.9667:ℝ) 0.9737)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.0607:ℚ):ℝ) ((0.0657:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9667:ℚ):ℝ) ((0.9737:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 8 (by norm_num) (by norm_num) (by norm_num) xx yy hq substantial_certificate

#print axioms actual_row_four_regrouped_wider_rectangle

end
end FranklS31RowFourRegrouped
#print axioms FranklS31RowFourRegrouped.adaptive_sound
