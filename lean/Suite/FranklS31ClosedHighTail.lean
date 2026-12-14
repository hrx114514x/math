import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklS31TailNumerics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace FranklS31ClosedHighTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31TightRowOne (E C sq ent a0 V m z energy M k0 hdelta charge feat P tailPoly constantAtSourceMean entropyPrice)
open FranklS31AllOriginalRankDebits
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option pp.maxSteps 700

def closedTailExpr (j : Fin 7) (right : Bool) (y l l₂ : E) : E :=
  let S := stripe j
  let τ := C S.tau
  let η := C S.eta
  let k := k0-C (originalSeven j).κ
  let x0 := C (xCut j)
  let q := C (qRat right)
  let N := C 0.015095317
  let ξ := C S.ξ
  let fc := C ((S.fl+S.fh)/2)
  let price := fun u : E => sq (u-fc)/N+ξ*(u-fc)
  let fixed := (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq τ)-η-
    Expr.join (price (C S.fl)) (price (C S.fh))
  let entropyAt := fun u v : E => -u*u.ln+v
  let ay := entropyAt y l/y
  let ay₂ := entropyAt (sq y) l₂/sq y
  let d := ay₂-k
  let com := y*d/m+m*sq τ/y
  let poly := (M+C 0.87125)*(1-l₂/sq y)-sq y*tailPoly (sq y)
  let sy := -2*M*(l/y)-poly+energy*com+η*m/y
  let L := -2*M-P (sq x0)
  let Δ := a0 q-ay
  let den := a0 x0-ay
  let cap := Expr.meet 1 (Δ/den)
  let u := a0 (C 0.91*y)-ay+(C 0.91).ln
  let lowerFeature := (1-cap)*u
  let vertex := fc-ξ*N/2
  let dist := Expr.join 0 (Expr.join (lowerFeature-vertex) (vertex-u))
  let lowPrice := sq dist/N-sq ξ*N/4
  z*(fixed+sy+Δ*(η*m/(x0*(1-x0.ln))-Expr.join (sy-L) 0/den)+lowPrice)


noncomputable def closedEnv (y : ℝ) : ℕ→ℝ
  | 0 => y
  | 1 => negMulLog (1-y)
  | 2 => negMulLog (1-y*y)
  | _ => 0

def closedExpr (j : Fin 7) (right : Bool) : E :=
  closedTailExpr j right (.coord 0) (.coord 1) (.coord 2)

theorem closedExpr_exact (j : Fin 7) (right : Bool) (y : ℝ) :
    (closedExpr j right).real (closedEnv y) =
      (tailExpr j right false (.coord 0)).real (tailEnv y) := by
  open FranklS31TightRowOne in
  simp only [closedExpr,closedTailExpr,tailExpr,a0,ent,V,P,feat,FranklS31TightRowOne.sq,
    if_neg Bool.false_ne_true,Expr.real,tailEnv,closedEnv,add_real,sub_real,mul_real,div_real,neg_real,
    zero_real,one_real,rat_real,negMulLog,neg_mul,sub_eq_add_neg,zero_add] <;> rfl

def negLogPoint (t : ℚ) : Bool × Box :=
  if t=0 then (true,Box.point 0)
  else ((-C t)*(C t).ln).intervalFast (fun _=>Box.point 0)

def complementaryBox (l h : ℚ) : Bool × Box :=
  let L := negLogPoint l
  let H := negLogPoint h
  (L.1 && H.1, ⟨L.2.lo,H.2.hi⟩)

def highBox (a b : ℚ) : ℕ→Box
  | 0 => ⟨a,b⟩
  | 1 => (complementaryBox (1-b) (1-a)).2
  | 2 => (complementaryBox (1-b*b) (1-a*a)).2
  | _ => Box.point 0

def highDirect (j : Fin 7) (right : Bool) (a b : ℚ) : Bool :=
  let E := (closedExpr j right).intervalFast (highBox a b)
  (complementaryBox (1-b) (1-a)).1 &&
    (complementaryBox (1-b*b) (1-a*a)).1 && E.1 && decide (goal j≤E.2.lo)

def highAdaptive (j : Fin 7) (right : Bool) (a b : ℚ) : Nat→Bool
  | 0 => highDirect j right a b
  | n+1 => if highDirect j right a b then true else
    let c := (a+b)/2
    highAdaptive j right a c n && highAdaptive j right c b n

def highProbe (j : Fin 7) (right : Bool) : Bool := highAdaptive j right 0.99 1 12

def anchorNeg (j : Fin 7) : Bool :=
  let g := tailBox 0.99 0.99
  let E := (tailBranch j (.coord 0)).intervalFast g
  E.1 && decide (E.2.hi<0)

def kNonneg (j : Fin 7) : Bool :=
  let E := (k0-C (originalSeven j).κ).intervalFast (fun _=>Box.point 0)
  E.1 && decide (0≤E.2.lo)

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

private theorem entropy_anti_upper : AntitoneOn binEntropy (Icc (1/2:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) binEntropy_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (differentiableAt_binEntropy (by linarith [hx.1]) hx.2.ne).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_binEntropy]
    exact sub_nonpos.mpr (Real.log_le_log (sub_pos.mpr hx.2) (by linarith [hx.1]))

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

private theorem highDirect_sound (j : Fin 7) (right : Bool) (a b : ℚ) (y : ℝ)
    (ha : (0.99:ℝ)≤a) (hb : (b:ℝ)≤1)
    (hy : y∈Set.Icc (a:ℝ) (b:ℝ)) (ok : highDirect j right a b=true) :
    (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y) := by
  simp only [highDirect,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hya : 0≤(a:ℝ) := by linarith
  have hyy : 0≤y := hya.trans hy.1
  have hyb : 0≤(b:ℝ) := hyy.trans hy.2
  have one : (complementaryBox (1-b) (1-a)).2.Holds (negMulLog (1-y)) := by
    apply complementaryBox_sound
    · push_cast; linarith [hy.2]
    · push_cast; linarith [hy.1]
    · push_cast; linarith
    · push_cast; linarith
    · exact ok.1.1.1
  have two : (complementaryBox (1-b*b) (1-a*a)).2.Holds (negMulLog (1-y*y)) := by
    apply complementaryBox_sound
    · push_cast; nlinarith only [mul_self_le_mul_self hyy hy.2]
    · push_cast; nlinarith only [mul_self_le_mul_self hya hy.1]
    · push_cast; nlinarith only [mul_self_le_mul_self hyb hb]
    · push_cast; nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤0.99) ha]
    · exact ok.1.1.2
  have env : ∀ i,(highBox a b i).Holds (closedEnv y i) := by
    intro i
    cases i with
    | zero => exact hy
    | succ i =>
      cases i with
      | zero => exact one
      | succ i =>
        cases i with
        | zero => exact two
        | succ i =>
          change (Box.point (0:ℚ)).Holds (0:ℝ)
          simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  rw [←closedExpr_exact]
  exact (Rat.cast_le.mpr ok.2).trans (intervalFast_sound _ _ _ env ok.1.2).1

theorem highAdaptive_sound (j : Fin 7) (right : Bool) (n : ℕ) (a b : ℚ) (y : ℝ)
    (ha : (0.99:ℝ)≤a) (hb : (b:ℝ)≤1)
    (hy : y∈Set.Icc (a:ℝ) (b:ℝ)) (ok : highAdaptive j right a b n=true) :
    (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y) := by
  induction n generalizing a b with
  | zero => exact highDirect_sound j right a b y ha hb hy ok
  | succ n ih =>
    by_cases H : highDirect j right a b=true
    · exact highDirect_sound j right a b y ha hb hy H
    · simp only [highAdaptive,if_neg H,Bool.and_eq_true] at ok
      let c : ℚ := (a+b)/2
      have hcl : (a:ℝ)≤(c:ℝ) := by dsimp [c]; push_cast; linarith [hy.1,hy.2]
      have hch : (c:ℝ)≤(b:ℝ) := by dsimp [c]; push_cast; linarith [hy.1,hy.2]
      rcases le_total y (c:ℝ) with h|h
      · exact ih a c ha (hch.trans hb) ⟨hy.1,h⟩ ok.1
      · exact ih c b (ha.trans hcl) hb ⟨h,hy.2⟩ ok.2

private theorem branch_at (j : Fin 7) (y : ℝ) :
    (tailBranch j (.coord 0)).real (tailEnv y) =
      binEntropy (y*y) - ((k0-C (originalSeven j).κ).real (tailEnv 0))* (y*y) -
      (sq (m*C (stripe j).tau)).real (tailEnv 0) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  open FranklS31TightRowOne in
  simp only [tailBranch,FranklS31TightRowOne.sq,ent,Expr.real,tailEnv,add_real,sub_real,mul_real,
     neg_real,zero_real,one_real,rat_real,negMulLog,neg_mul,sub_eq_add_neg,zero_add] <;> rfl

private theorem branch_high_neg (j : Fin 7) (y : ℝ) (hy : y∈Icc (0.99:ℝ) 1)
    (hA : anchorNeg j=true) (hK : kNonneg j=true) :
    (tailBranch j (.coord 0)).real (tailEnv y)<0 := by
  have hZ : ∀ i,(Box.point 0).Holds (tailEnv 0 i) := by
    intro i
    rcases i with _|i <;> (simpa only [Rat.cast_zero] using holds_point (0:ℚ))
  have hP : ∀ i,(tailBox 0.99 0.99 i).Holds (tailEnv (0.99:ℝ) i) := by
    intro i
    rcases i with _|i
    · norm_num [tailBox,tailEnv,Box.Holds]
    · simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  simp only [anchorNeg,kNonneg,Bool.and_eq_true,decide_eq_true_eq] at hA hK
  have hA' := ((intervalFast_sound (tailBranch j (.coord 0)) _ _ hP hA.1).2).trans_lt (Rat.cast_lt.mpr hA.2)
  have hK' : 0≤(k0-C (originalSeven j).κ).real (tailEnv 0) :=
    (by exact_mod_cast hK.2 : (0:ℝ)≤((k0-C (originalSeven j).κ).intervalFast (fun _=>Box.point 0)).2.lo).trans
      (intervalFast_sound _ _ _ hZ hK.1).1
  rw [branch_at] at hA' ⊢
  have hsq : (0.99:ℝ)*0.99≤y*y := mul_self_le_mul_self (by norm_num) hy.1
  have hsq' : y*y≤1 := by nlinarith only [mul_self_le_mul_self (by linarith [hy.1] : 0≤y) hy.2]
  have A : (0.99:ℝ)*0.99∈Icc (1/2:ℝ) 1 := by constructor <;> norm_num
  have B : y*y∈Icc (1/2:ℝ) 1 :=
    ⟨(by norm_num : (1/2:ℝ)≤(0.99:ℝ)*0.99).trans hsq,hsq'⟩
  have H := entropy_anti_upper A B hsq
  have K := mul_le_mul_of_nonneg_left hsq hK'
  linarith

theorem closed_high_tail_sound (j : Fin 7) (right : Bool)
    (hA : anchorNeg j=true) (hK : kNonneg j=true) (hE : highProbe j right=true)
    {y : ℝ} (hy : y∈Icc (0.99:ℝ) 1) :
    let gap := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<gap→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  have hneg := branch_high_neg j y hy hA hK
  have hp : y∈Icc ((0.99:ℚ):ℝ) ((1:ℚ):ℝ) := by exact_mod_cast hy
  exact ⟨fun h=>(not_lt_of_gt hneg h).elim,
    fun _=>highAdaptive_sound j right 12 0.99 1 y (by norm_num) (by norm_num) hp hE,
    fun h=>(hneg.ne h).elim⟩

theorem all_seven_closed_hightail_witness :
    ∀ (j : Fin 7) (right : Bool), anchorNeg j=true ∧ kNonneg j=true ∧ highProbe j right=true := by
  native_decide

theorem all_seven_actual_closed_high_tail (j : Fin 7) (right : Bool) {y : ℝ}
    (hy : y∈Icc (0.99:ℝ) 1) :
    let gap := (tailBranch j (.coord 0)).real (tailEnv y)
    gap<0 ∧ (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y) := by
  obtain ⟨hA,hK,hE⟩ := all_seven_closed_hightail_witness j right
  have hneg := branch_high_neg j y hy hA hK
  exact ⟨hneg,(closed_high_tail_sound j right hA hK hE hy).2.1 hneg⟩

end FranklS31ClosedHighTail
#print axioms FranklS31ClosedHighTail.closed_high_tail_sound
#print axioms FranklS31ClosedHighTail.all_seven_actual_closed_high_tail
