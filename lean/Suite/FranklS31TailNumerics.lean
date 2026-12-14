import Suite.FranklS31SevenSingletonCore
import Suite.FranklS31IntervalFast
import Suite.FranklS31SmallRateTail

namespace FranklS31TailNumerics
open Set Real
open FranklS31Directed FranklS31SevenSingleton
open FranklS31TightRowOne (E C sq ent a0 V m z energy M k0 hdelta charge feat P constantAtSourceMean entropyPrice)
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference

def qRat (right : Bool) : ℚ := if right then 0.8556 else 0.85248
def xCut (j : Fin 7) : ℚ := min (1/256) ((stripe j).eta/64)
def tailBranch (j : Fin 7) (y : E) : E :=
  let τ := C (stripe j).tau
  let k := k0-C (originalSeven j).κ
  ent (sq y)-k*sq y-sq (m*τ)
def tailExpr (j : Fin 7) (right lower : Bool) (y : E) : E :=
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
  let shift := 2*charge/(m*τ+(.sqrt (sq (m*τ)-charge)))
  let fixed := (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq τ)-η-
    Expr.join (price (C S.fl)) (price (C S.fh))
  let d := a0 (sq y)-k
  let com := if lower then
      let u := Expr.sqrt d
      2*τ*u+(Expr.meet 0 (hdelta-shift*u))/m
    else y*d/m+m*sq τ/y
  let sy := -2*M*V y-P (sq y)+energy*com+η*m/y
  let L := -2*M-P (sq x0)
  let Δ := a0 q-a0 y
  let den := a0 x0-a0 y
  let cap := Expr.meet 1 (Δ/den)
  let u := feat y
  let lowerFeature := (1-cap)*u
  let vertex := fc-ξ*N/2
  let dist := Expr.join 0 (Expr.join (lowerFeature-vertex) (vertex-u))
  let lowPrice := sq dist/N-sq ξ*N/4
  z*(fixed+sy+Δ*(η*m/(x0*(1-x0.ln))-Expr.join (sy-L) 0/den)+lowPrice)

def tailTile (right : Bool) (i : ℕ) : ℕ→Box
  | 0 =>
    let q := qRat right
    let step := (0.99-q)/128
    ⟨q+(i:ℚ)*step,q+((i:ℚ)+1)*step⟩
  | _ => Box.point 0

def evalTail (j : Fin 7) (right lower : Bool) (i : ℕ) : Bool :=
  let a := (tailExpr j right lower (.coord 0)).intervalFast (tailTile right i)
  a.1 && decide (goal j≤a.2.lo)
def checkTile (j : Fin 7) (right : Bool) (i : ℕ) : Bool :=
  let B := (tailBranch j (.coord 0)).intervalFast (tailTile right i)
  B.1 && (
    if 0≤B.2.lo then evalTail j right true i
    else if B.2.hi≤0 then evalTail j right false i
    else evalTail j right true i && evalTail j right false i)
def checkTail (j : Fin 7) (right : Bool) : Bool := (List.range 128).all (checkTile j right)

def tailEnv (y : ℝ) : ℕ→ℝ
  | 0 => y | _ => 0

theorem branch_choice_guard (j : Fin 7) (right : Bool) (i : ℕ) (y : ℝ)
    (hy : ∀ k,(tailTile right i k).Holds (tailEnv y k))
    (check : checkTile j right i=true) :
    let b := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<b→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (b<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (b=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  let B := (tailBranch j (.coord 0)).intervalFast (tailTile right i)
  have hc : B.1=true ∧ (if 0≤B.2.lo then evalTail j right true i
    else if B.2.hi≤0 then evalTail j right false i
    else evalTail j right true i && evalTail j right false i)=true := by
    simpa only [checkTile,Bool.and_eq_true] using check
  have hBox := intervalFast_sound (tailBranch j (.coord 0)) (tailEnv y) (tailTile right i) hy hc.1
  have bound (lower : Bool) (hv : evalTail j right lower i=true) :
      (goal j:ℝ)≤(tailExpr j right lower (.coord 0)).real (tailEnv y) := by
    simp only [evalTail,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact ((Rat.cast_le (K:=ℝ)).2 hv.2).trans
      (intervalFast_sound (tailExpr j right lower (.coord 0)) _ _ hy hv.1).1
  let b := (tailBranch j (.coord 0)).real (tailEnv y)
  obtain ⟨_,hc⟩ := hc
  by_cases hlow : 0≤B.2.lo
  · have hlo : (0:ℝ)≤(B.2.lo:ℝ) := by exact_mod_cast hlow
    have hb : 0≤b := hlo.trans hBox.1
    rw [if_pos hlow] at hc
    exact ⟨fun _=>bound true hc,fun h=>(not_lt_of_ge hb h).elim,fun _=>Or.inl (bound true hc)⟩
  · rw [if_neg hlow] at hc
    by_cases hhigh : B.2.hi≤0
    · have hhi : (B.2.hi:ℝ)≤0 := by exact_mod_cast hhigh
      have hb : b≤0 := hBox.2.trans hhi
      rw [if_pos hhigh] at hc
      exact ⟨fun h=>(not_lt_of_ge hb h).elim,fun _=>bound false hc,fun _=>Or.inr (bound false hc)⟩
    · rw [if_neg hhigh,Bool.and_eq_true] at hc
      exact ⟨fun _=>bound true hc.1,fun _=>bound false hc.2,fun _=>Or.inl (bound true hc.1)⟩

private theorem uniform_grid_covers (a d q : ℝ) (n : ℕ) (hd : 0≤d)
    (hn : 0<n) (hl : a≤q) (hh : q≤a+n*d) :
    ∃ i : ℕ, i<n ∧ a+i*d≤q ∧ q≤a+(i+1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : q≤a+n*d
    · by_cases h0 : n=0
      · subst n
        refine ⟨0,by omega,by simpa using hl,?_⟩
        simpa using hh
      · obtain ⟨i,hi,h₁,h₂⟩ := ih (Nat.pos_of_ne_zero h0) h
        exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩
    · refine ⟨n,Nat.lt_succ_self n,(le_of_not_ge h),?_⟩
      simpa [Nat.cast_succ] using hh

/-- A directed row-level Boolean witness covers every y of the actual
truncated upper-rate interval, not only the mesh vertices. -/
theorem truncated_tail_row_sound (j : Fin 7) (right : Bool)
    (checked : checkTail j right=true) {y : ℝ}
    (hy : y∈Set.Icc (qRat right:ℝ) (0.99:ℝ)) :
    let b := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<b→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (b<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (b=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  let q : ℝ := qRat right
  let step : ℝ := (0.99-q)/128
  have hs : 0≤step := by
    cases right <;> norm_num [step,q,qRat]
  obtain ⟨i,hi,jl,jh⟩ := uniform_grid_covers q step y 128 hs (by omega) hy.1
    (by change y≤q+(128:ℝ)*((0.99-q)/128)
        rw [show q+(128:ℝ)*((0.99-q)/128)=0.99 by ring]; exact hy.2)
  have henv : ∀ k,(tailTile right i k).Holds (tailEnv y k) := by
    intro k
    rcases k with _|k
    · unfold tailTile Box.Holds tailEnv
      push_cast
      exact ⟨jl,jh⟩
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  exact branch_choice_guard j right i y henv ((List.all_eq_true.mp checked) i (List.mem_range.mpr hi))


/-- Split only the cells that fail the direct test. A fixed finite
depth is a resource bound, never a success fallback. -/
def evalBox (j : Fin 7) (right lower : Bool) (g : ℕ→Box) : Bool :=
  let a := (tailExpr j right lower (.coord 0)).intervalFast g
  a.1 && decide (goal j≤a.2.lo)
def tailBox (a b : ℚ) : ℕ→Box
  | 0 => ⟨a,b⟩
  | _ => Box.point 0
def checkBox (j : Fin 7) (right : Bool) (a b : ℚ) : Bool :=
  let g := tailBox a b
  let B := (tailBranch j (.coord 0)).intervalFast g
  B.1 && (
    if 0≤B.2.lo then evalBox j right true g
    else if B.2.hi≤0 then evalBox j right false g
    else evalBox j right true g && evalBox j right false g)
def adaptive (j : Fin 7) (right : Bool) (a b : ℚ) : Nat→Bool
  | 0 => checkBox j right a b
  | n+1 =>
    if checkBox j right a b then true
    else
      let m := (a+b)/2
      adaptive j right a m n && adaptive j right m b n

def compactTail (j : Fin 7) (right : Bool) : Bool :=
  adaptive j right (qRat right) 0.99 13

theorem tail_row1_right_witness : compactTail (0:Fin 7) true=true := by native_decide

theorem adaptive_box_guard (j : Fin 7) (right : Bool) (a b : ℚ) (y : ℝ)
    (hy : ∀ k,(tailBox a b k).Holds (tailEnv y k))
    (check : checkBox j right a b=true) :
    let b := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<b→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (b<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (b=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  let B := (tailBranch j (.coord 0)).intervalFast (tailBox a b)
  have hc : B.1=true ∧ (if 0≤B.2.lo then evalBox j right true (tailBox a b)
    else if B.2.hi≤0 then evalBox j right false (tailBox a b)
    else evalBox j right true (tailBox a b) && evalBox j right false (tailBox a b))=true := by
    simpa only [checkBox,Bool.and_eq_true] using check
  have hBox := intervalFast_sound (tailBranch j (.coord 0)) (tailEnv y) (tailBox a b) hy hc.1
  have bound (lower : Bool) (hv : evalBox j right lower (tailBox a b)=true) :
      (goal j:ℝ)≤(tailExpr j right lower (.coord 0)).real (tailEnv y) := by
    simp only [evalBox,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact ((Rat.cast_le (K:=ℝ)).2 hv.2).trans
      (intervalFast_sound (tailExpr j right lower (.coord 0)) _ _ hy hv.1).1
  let b := (tailBranch j (.coord 0)).real (tailEnv y)
  obtain ⟨_,hc⟩ := hc
  by_cases hlow : 0≤B.2.lo
  · have hlo : (0:ℝ)≤(B.2.lo:ℝ) := by exact_mod_cast hlow
    have hb : 0≤b := hlo.trans hBox.1
    rw [if_pos hlow] at hc
    exact ⟨fun _=>bound true hc,fun h=>(not_lt_of_ge hb h).elim,fun _=>Or.inl (bound true hc)⟩
  · rw [if_neg hlow] at hc
    by_cases hhigh : B.2.hi≤0
    · have hhi : (B.2.hi:ℝ)≤0 := by exact_mod_cast hhigh
      have hb : b≤0 := hBox.2.trans hhi
      rw [if_pos hhigh] at hc
      exact ⟨fun h=>(not_lt_of_ge hb h).elim,fun _=>bound false hc,fun _=>Or.inr (bound false hc)⟩
    · rw [if_neg hhigh,Bool.and_eq_true] at hc
      exact ⟨fun _=>bound true hc.1,fun _=>bound false hc.2,fun _=>Or.inl (bound true hc.1)⟩


theorem adaptive_tail_sound (j : Fin 7) (right : Bool) (n : Nat) {a b : ℚ} {y : ℝ}
    (hy : y∈Set.Icc (a:ℝ) (b:ℝ)) (hc : adaptive j right a b n=true) :
    let gap := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<gap→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  have direct (ok : checkBox j right a b=true) :
      let gap := (tailBranch j (.coord 0)).real (tailEnv y)
      (0<gap→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
      (gap<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
      (gap=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
        (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
    apply adaptive_box_guard j right a b y _ ok
    intro i
    rcases i with _|i
    · exact hy
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  induction n generalizing a b with
  | zero => exact direct hc
  | succ n ih =>
    by_cases h : checkBox j right a b=true
    · exact direct h
    · simp only [adaptive,if_neg h,Bool.and_eq_true] at hc
      rcases le_total y ((((a+b)/2:ℚ):ℝ)) with l|r
      · refine ih ⟨hy.1,l⟩ hc.1 ?_
        intro H
        apply adaptive_box_guard j right a ((a+b)/2) y _ H
        intro i
        rcases i with _|i
        · exact ⟨hy.1,l⟩
        · change (Box.point (0:ℚ)).Holds (0:ℝ)
          simpa only [Rat.cast_zero] using holds_point (0:ℚ)
      · refine ih ⟨r,hy.2⟩ hc.2 ?_
        intro H
        apply adaptive_box_guard j right ((a+b)/2) b y _ H
        intro i
        rcases i with _|i
        · exact ⟨r,hy.2⟩
        · change (Box.point (0:ℚ)).Holds (0:ℝ)
          simpa only [Rat.cast_zero] using holds_point (0:ℚ)


theorem actual_row1_right_tail_directed {y : ℝ} (hy : y∈Set.Icc (0.8556:ℝ) 0.99) :
    let gap := (tailBranch (0:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 0:ℝ)≤(tailExpr 0 true true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 0:ℝ)≤(tailExpr 0 true false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 0:ℝ)≤(tailExpr 0 true true (.coord 0)).real (tailEnv y) ∨
      (goal 0:ℝ)≤(tailExpr 0 true false (.coord 0)).real (tailEnv y)) := by
  apply adaptive_tail_sound 0 true 13 (a:=qRat true) (b:=0.99)
  · norm_num [qRat] at hy ⊢
    exact hy
  · exact tail_row1_right_witness


end FranklS31TailNumerics
#print axioms FranklS31TailNumerics.tail_row1_right_witness

#print axioms FranklS31TailNumerics.branch_choice_guard

#print axioms FranklS31TailNumerics.truncated_tail_row_sound

#print axioms FranklS31TailNumerics.adaptive_tail_sound

#print axioms FranklS31TailNumerics.actual_row1_right_tail_directed
