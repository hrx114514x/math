import Suite.FranklS31RowFiveNewActual
import Suite.FranklS31ClosedHighTail

namespace FranklS31RowFiveClosedTop
open Set Real FranklS31Directed
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31TwoRateWeight FranklS31FeatureGram
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31TightRowOne (E C m z energy M a0 ent P V feat tailPoly
  sub_real add_real mul_real div_real neg_real rat_real zero_real one_real two_real)
open FranklS31RowFiveNewActual (constrainedStress scaled_row_five_is_actual)
open FranklS31RowFourWide (R)
open FranklS31ClosedHighTail (negLogPoint complementaryBox)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
set_option pp.maxSteps 160

def sqE := FranklS31TightRowOne.sq

def closedPair : E :=
  let q := (.coord 0 : E)
  let x := (.coord 1 : E)
  let y := (.coord 2 : E)
  let l := (.coord 3 : E)
  let l₂ := (.coord 4 : E)
  let ay := (-y*y.ln+l)/y
  let ay₂ := (-sqE y*(sqE y).ln+l₂)/sqE y
  let py := (M+C 0.87125)*(1-l₂/sqE y)-sqE y*tailPoly (sqE y)
  let fy := a0 (C 0.91*y)-ay+(C 0.91).ln
  let cy := y*(ay₂-kE 4)/m+m*sqE (tauE 4)/y
  let sy := -2*M*(l/y)-py+energy*cy+etaE 4*m/y
  let w := (a0 q-ay)/(a0 x-ay)
  z*(fixedE 4+βE*a0 q+w*siteAST 4 false x+(1-w)*sy+
    w*(1-w)*(P (sqE x)+py-2*P (x*y))+priceE 4 (w*feat x+(1-w)*fy))

noncomputable def closedR (q x y : ℝ) : ℕ→ℝ
  | 0 => q | 1 => x | 2 => y | 3 => negMulLog (1-y) | 4 => negMulLog (1-y*y) | _ => 0

theorem closedPair_eq (q x y : ℝ) :
    closedPair.real (closedR q x y)=constrainedStress.real (R q x y) := by
  open FranklS31TightRowOne in
  simp only [closedPair,constrainedStress,closedR,R,priceE,siteAST,commonAST,
    Bool.false_eq_true,if_false,feat,P,V,a0,ent,sqE,FranklS31TightRowOne.sq,
    negMulLog, neg_mul, sub_eq_add_neg, zero_add, Expr.real, sub_real,add_real,mul_real,div_real,neg_real,rat_real,zero_real,one_real,two_real]
  <;> rfl

private theorem negMulLog_mono_small : MonotoneOn negMulLog (Icc (0:ℝ) (1/50)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_negMulLog.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (differentiableAt_negMulLog hx.1.ne').differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_negMulLog hx.1.ne']
    have hlo : x≤Real.exp (-1) := by
      rw [Real.exp_neg]
      rw [←one_div]
      apply (le_div_iff₀ (Real.exp_pos 1)).2
      nlinarith only [mul_le_mul_of_nonneg_right hx.2.le (Real.exp_pos 1).le,
        Real.exp_one_lt_d9]
    have hlog := (Real.log_le_iff_le_exp hx.1).2 hlo
    linarith

private theorem negLogPoint_sound (t : ℚ) (h : (negLogPoint t).1=true) :
    (negLogPoint t).2.Holds (negMulLog (t:ℝ)) := by
  by_cases ht : t=0
  · subst t
    simpa [negLogPoint] using holds_point (0:ℚ)
  · unfold negLogPoint at h ⊢
    rw [if_neg ht] at h ⊢
    have H := intervalFast_sound ((-C t)*(C t).ln) (fun _=>0) (fun _=>Box.point 0)
      (fun _=>by simpa only [Rat.cast_zero] using holds_point (0:ℚ)) h
    simpa [negMulLog,FranklS31TightRowOne.C,Expr.real] using H

private theorem complementaryBox_sound (l h : ℚ) (t : ℝ)
    (hl : (l:ℝ)≤t) (hh : t≤(h:ℝ)) (h0 : (0:ℝ)≤l) (h1 : (h:ℝ)≤1/50)
    (ok : (complementaryBox l h).1=true) :
    (complementaryBox l h).2.Holds (negMulLog t) := by
  simp only [complementaryBox,Bool.and_eq_true] at ok
  have L := negLogPoint_sound l ok.1
  have H := negLogPoint_sound h ok.2
  exact ⟨L.1.trans (negMulLog_mono_small ⟨h0,hl.trans (hh.trans h1)⟩ ⟨h0.trans hl,hh.trans h1⟩ hl),
    (negMulLog_mono_small ⟨h0.trans hl,hh.trans h1⟩ ⟨(h0.trans hl).trans hh,h1⟩ hh).trans H.2⟩


def closedBox (p a b c d : ℚ) : ℕ→Box
  | 0 => Box.point p | 1 => ⟨a,b⟩ | 2 => ⟨c,d⟩
  | 3 => (complementaryBox (1-d) (1-c)).2
  | 4 => (complementaryBox (1-d*d) (1-c*c)).2
  | _ => Box.point 0

theorem closedBox_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hc : (0.99:ℝ)≤c) (hd : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (h₁ : (complementaryBox (1-d) (1-c)).1=true)
    (h₂ : (complementaryBox (1-d*d) (1-c*c)).1=true) :
    ∀ i,(closedBox p a b c d i).Holds (closedR p x y i) := by
  have hya : 0≤(c:ℝ) := by linarith
  have hyy : 0≤y := hya.trans hy.1
  have hyb : 0≤(d:ℝ) := hyy.trans hy.2
  have one : (complementaryBox (1-d) (1-c)).2.Holds (negMulLog (1-y)) := by
    apply complementaryBox_sound
    · push_cast; linarith [hy.2]
    · push_cast; linarith [hy.1]
    · push_cast; linarith
    · push_cast; linarith
    · exact h₁
  have two : (complementaryBox (1-d*d) (1-c*c)).2.Holds (negMulLog (1-y*y)) := by
    apply complementaryBox_sound
    · push_cast; nlinarith only [mul_self_le_mul_self hyy hy.2]
    · push_cast; nlinarith only [mul_self_le_mul_self hya hy.1]
    · push_cast; nlinarith only [mul_self_le_mul_self hyb hd]
    · push_cast; nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤0.99) hc]
    · exact h₂
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  rcases i with _|i
  · exact one
  rcases i with _|i
  · exact two
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

def checkedTop (p a b c d : ℚ) : Bool :=
  let ρ := closedBox p a b c d
  let X := (tailBranch 4 (.coord 1)).intervalFast ρ
  let F := closedPair.intervalFast ρ
  (complementaryBox (1-d) (1-c)).1 &&
    (complementaryBox (1-d*d) (1-c*c)).1 &&
    X.1 && F.1 && decide (X.2.hi<0 ∧ (0.02545:ℚ)≤F.2.lo)

theorem checkedTop_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hc : (0.99:ℝ)≤c) (hd : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (H : checkedTop p a b c d=true) :
    (0.02545:ℝ)≤actualPair (4:Fin 7) (p:ℝ) x y := by
  simp only [checkedTop,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with ⟨⟨⟨⟨h₁,h₂⟩,hₓ⟩,hF⟩,hX,hL⟩
  have E := closedBox_sound p hc hd hx hy h₁ h₂
  have X := (intervalFast_sound (tailBranch 4 (.coord 1)) _ _ E hₓ).2
  have xN : branchR 4 x<0 := X.trans_lt (Rat.cast_lt_zero.mpr hX)
  have yN : branchR 4 y<0 :=
    (FranklS31ClosedHighTail.all_seven_actual_closed_high_tail 4 false ⟨hc.trans hy.1,hy.2.trans hd⟩).1
  have bound := (intervalFast_sound closedPair _ _ E hF).1
  rw [closedPair_eq,scaled_row_five_is_actual _ _ _ xN yN] at bound
  exact (Rat.cast_le.mpr hL).trans bound

def bothTop (a b c d : ℚ) : Bool :=
  checkedTop 0.85248 a b c d && checkedTop 0.8556 a b c d

def mid (a b : ℚ) := (a+b)/2

def adaptiveTop (a b c d : ℚ) : ℕ→Bool
  | 0 => bothTop a b c d
  | n+1 => if bothTop a b c d then true else
    if d-c≤b-a then adaptiveTop a (mid a b) c d n && adaptiveTop (mid a b) b c d n
    else adaptiveTop a b c (mid c d) n && adaptiveTop a b (mid c d) d n

theorem bothTop_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (hc : (0.99:ℝ)≤c) (done : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : bothTop a b c d=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  simp only [bothTop,Bool.and_eq_true] at H
  have HL := checkedTop_sound 0.85248 hc done hx hy H.1
  have HR := checkedTop_sound 0.8556 hc done hx hy H.2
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

theorem adaptiveTop_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (hc : (0.99:ℝ)≤c) (done : (d:ℝ)≤1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : adaptiveTop a b c d n=true) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact bothTop_sound apos sep hc done hx hy hq ok
  | succ n ih =>
    by_cases H : bothTop a b c d=true
    · exact bothTop_sound apos sep hc done hx hy hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveTop,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) hc done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep hc done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptiveTop,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep hc (M.2.trans done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) (hc.trans M.1) done hx ⟨hr,hy.2⟩ ok.2


end
end FranklS31RowFiveClosedTop
#print axioms FranklS31RowFiveClosedTop.adaptiveTop_sound
