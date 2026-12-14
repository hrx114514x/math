import Suite.FranklV22ShiftRatLogFast
import Suite.FranklV22YZActualTwoAxisCenter

namespace FranklV22YZFastJet
open Real Finset
open FranklV22YZIntervals
open FranklV22ShiftRatLogFast FranklV22ShiftRatEntropy
open FranklV22ShiftEntropyConcave
open FranklV22YZPlaneIntervals
open FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetProgram (opR constJ const_ok)
open FranklV22YZEarlyOrientationTile (Op)
open FranklV22YZB21K3Mean (E val)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)
set_option maxHeartbeats 1850000

def fastLogQ (a : QInterval) : QInterval := ⟨fastLo a.lo,fastHi a.hi⟩

theorem fastLog_ok {a : QInterval} {x : ℝ} (ha : Holds a x) (hp : 0<a.lo) (hP : 0<a.hi)
    (hl : 1≤FranklV22ShiftRatLog.normalized a.lo) (hr : 1≤FranklV22ShiftRatLog.normalized a.hi) :
    Holds (fastLogQ a) (log x) := by
  have H : 0<(a.lo:ℝ) := Rat.cast_pos.mpr hp
  have Hx := H.trans_le ha.1
  exact ⟨(directed_fast_log _ hp hl).1.trans (Real.log_le_log H ha.1),
    (Real.log_le_log Hx ha.2).trans (directed_fast_log _ hP hr).2⟩

def fastHlo (x : ℚ) : ℚ :=
  if x=0 ∨ x=1 then 0 else -x*fastHi x-(1-x)*fastHi (1-x)

def fastHhi (x : ℚ) : ℚ :=
  if x=0 ∨ x=1 then 0 else -x*fastLo x-(1-x)*fastLo (1-x)

theorem fastBoundedH (x : ℚ) (hx : valid x) :
    (fastHlo x : ℝ)≤h (x:ℝ) ∧ h (x:ℝ)≤(fastHhi x : ℝ) := by
  rcases hx with rfl | rfl | ⟨h₁,h₂⟩
  · simp [fastHlo,fastHhi,h]
  · simp [fastHlo,fastHhi,h]
  have h₁' := directed_fast_log x h₁.1 h₁.2
  have h₂' := directed_fast_log (1-x) h₂.1 h₂.2
  have hp : (0:ℝ)<(x:ℝ) := by exact_mod_cast h₁.1
  have hc : 0<1-(x:ℝ) := by exact_mod_cast h₂.1
  have hn : ¬ (x=0 ∨ x=1) := by
    rintro (rfl|rfl)
    · exact (lt_irrefl _) h₁.1
    · have h₂ := h₂.1
      norm_num at h₂
  unfold fastHlo fastHhi h
  simp only [if_neg hn]
  push_cast at h₂' ⊢
  constructor
  · exact sub_le_sub (mul_le_mul_of_nonpos_left h₁'.2 (neg_nonpos.mpr hp.le))
      (mul_le_mul_of_nonneg_left h₂'.2 hc.le)
  · exact sub_le_sub (mul_le_mul_of_nonpos_left h₁'.1 (neg_nonpos.mpr hp.le))
      (mul_le_mul_of_nonneg_left h₂'.1 hc.le)

private theorem weaken {a b : QInterval} {x : ℝ} (H : Holds a x)
    (lo : b.lo ≤ a.lo) (hi : a.hi ≤ b.hi) : Holds b x :=
  ⟨(Rat.cast_le.mpr lo).trans H.1, H.2.trans (Rat.cast_le.mpr hi)⟩

private def fastHbox (a : QInterval) : QInterval :=
  ⟨min (fastHlo a.lo) (fastHlo a.hi),
    if a.hi ≤ 1/2 then fastHhi a.hi else if 1/2 ≤ a.lo then fastHhi a.lo
    else fastHi 2⟩

private theorem fastHbox_ok {a : QInterval} {x : ℝ} (H : Holds a x)
    (a0 : 0≤a.lo) (a1 : a.hi≤1) (l : valid a.lo) (r : valid a.hi) :
    Holds (fastHbox a) (h x) := by
  have bounds := h_closed_interval_bounds (a.lo:ℝ) x (a.hi:ℝ)
    (Rat.cast_nonneg.mpr a0) H.1 H.2 (by exact_mod_cast a1)
  have L := fastBoundedH _ l
  have R := fastBoundedH _ r
  constructor
  · change ((min (fastHlo a.lo) (fastHlo a.hi):ℚ):ℝ) ≤ h x
    push_cast
    exact (min_le_min L.1 R.1).trans bounds.1
  · change h x ≤ ((if a.hi ≤ 1/2 then fastHhi a.hi else if 1/2 ≤ a.lo then fastHhi a.lo
       else fastHi 2 : ℚ):ℝ)
    have ds : FranklV22ShiftRatLog.shift (2:ℚ) = 0 := by
      change FranklV22ShiftRatLog.dyadic (31+1) 2 = 0
      rw [FranklV22ShiftRatLog.dyadic]
      norm_num
    have nn : (1:ℚ) ≤ FranklV22ShiftRatLog.normalized 2 := by
      rw [FranklV22ShiftRatLog.normalized,ds]
      norm_num
    by_cases lo : a.hi≤1/2
    · have lo' : (a.hi:ℝ)≤1/2 := by
        have b : (a.hi:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr lo
        norm_num at b ⊢
        exact b
      rw [if_pos lo] 
      exact (bounds.2.trans_eq (if_pos lo')).trans R.2
    · have lo' : ¬(a.hi:ℝ)≤1/2 := by
        intro b
        have bb : (a.hi:ℝ) ≤ ((1/2:ℚ):ℝ) := by norm_num; exact b
        exact lo (Rat.cast_le.mp bb)
      rw [if_neg lo]
      by_cases hi : 1/2≤a.lo
      · have hi' : (1/2:ℝ)≤a.lo := by
          have b : ((1/2:ℚ):ℝ) ≤ (a.lo:ℝ) := Rat.cast_le.mpr hi
          norm_num at b ⊢
          exact b
        rw [if_pos hi]
        exact (bounds.2.trans_eq (by rw [if_neg lo',if_pos hi'])).trans L.2
      · have hi' : ¬(1/2:ℝ)≤a.lo := by
          intro b
          have bb : ((1/2:ℚ):ℝ) ≤ (a.lo:ℝ) := by norm_num; exact b
          exact hi (Rat.cast_le.mp bb)
        rw [if_neg hi]
        exact (bounds.2.trans_eq (by rw [if_neg lo',if_neg hi'])).trans
          (by simpa using (directed_fast_log 2 (by decide) nn).2)


private def granularity : ℚ := 2^104
private def roundBox (a : QInterval) : QInterval :=
  ⟨(⌊a.lo * granularity⌋ : ℤ) / granularity,
   (⌈a.hi * granularity⌉ : ℤ) / granularity⟩

private theorem roundBox_ok {a : QInterval} {x : ℝ} (H : Holds a x) :
    Holds (roundBox a) x := by
  apply weaken H
  · change (⌊a.lo * granularity⌋ : ℚ) / granularity ≤ a.lo
    apply (div_le_iff₀ (show 0 < granularity by norm_num [granularity])).2
    exact Int.floor_le _
  · change a.hi ≤ (⌈a.hi * granularity⌉ : ℚ) / granularity
    apply (le_div_iff₀ (show 0 < granularity by norm_num [granularity])).2
    exact Int.le_ceil _

def fastLogJ (A : Jet) : Jet := ⟨roundBox (fastLogQ A.val),rdiv A.der A.val⟩
def fastEntJ (A : Jet) : Jet := ⟨roundBox (fastHbox A.val),rmul (roundBox (fastLogQ (oddsI A.val))) A.der⟩

theorem fastLogJ_ok {A : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem A f t)
    (lo : validLog A.val.lo) (hi : validLog A.val.hi) :
    Sem (fastLogJ A) (fun z => log (f z)) t := by
  obtain ⟨v,d,p,h⟩ := H
  refine ⟨roundBox_ok (fastLog_ok v lo.1 hi.1 lo.2 hi.2),d/f t,rdiv_ok p v lo.1,?_⟩
  simpa [div_eq_mul_inv, mul_comm] using h.log (posH v lo.1).ne'

theorem fastEntJ_ok {A : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem A f t)
    (lo : 0<A.val.lo) (hi : A.val.hi<1) (vLo : valid A.val.lo) (vHi : valid A.val.hi)
    (lOdds : validLog (oddsI A.val).lo) (hOdds : validLog (oddsI A.val).hi) :
    Sem (fastEntJ A) (fun z => h (f z)) t := by
  obtain ⟨v,d,p,hF⟩ := H
  have pos : 0<f t := posH v lo
  have lt1 : f t<1 := v.2.trans_lt (by exact_mod_cast hi)
  have one : (0:ℝ)<1-f t := sub_pos.mpr lt1
  have HH : HasDerivAt h (log (1-f t)-log (f t)) (f t) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact hasDerivAt_binEntropy pos.ne' lt1.ne
  have HX : Holds (oddsI A.val) ((1-f t)/(f t)) := by
    apply rdiv_ok _ v lo
    exact sub_ok (by simpa using (point_ok (1:ℚ))) v
  have HL := fastLog_ok HX lOdds.1 hOdds.1 lOdds.2 hOdds.2
  refine ⟨roundBox_ok (fastHbox_ok v lo.le hi.le vLo vHi),log ((1-f t)/f t)*d,rmul_ok (roundBox_ok HL) p,?_⟩
  rw [log_div one.ne' pos.ne']
  exact HH.comp t hF

def fastOpJ (o : Op) (A B : Jet) : Option Jet :=
  match o with
  | .add => some (addJ A B)
  | .sub => some (subJ A B)
  | .mul => some (mulJ A B)
  | .div => if 0<B.val.lo then some (divJ A B) else none
  | .log => if validLog A.val.lo ∧ validLog A.val.hi then some (fastLogJ A) else none
  | .ent => if 0<A.val.lo ∧ A.val.hi<1 ∧ valid A.val.lo ∧ valid A.val.hi ∧
      validLog (oddsI A.val).lo ∧ validLog (oddsI A.val).hi then some (fastEntJ A) else none
  | .max | .min => none

theorem fastOp_ok (o : Op) {A B C : Jet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Sem A f x) (hg : Sem B g x) (H : fastOpJ o A B = some C) :
    Sem C (fun t => opR o (f t) (g t)) x := by
  cases o
  · exact (Option.some.inj H) ▸ addJ_ok hf hg
  · exact (Option.some.inj H) ▸ subJ_ok hf hg
  · exact (Option.some.inj H) ▸ mulJ_ok hf hg
  · simp only [fastOpJ] at H
    split at H
    next ht => exact (Option.some.inj H) ▸ divJ_ok hf hg ht
    next => contradiction
  · simp only [fastOpJ] at H
    split at H
    next ht => exact (Option.some.inj H) ▸ fastLogJ_ok hf ht.1 ht.2
    next => contradiction
  · simp only [fastOpJ] at H
    split at H
    next ht =>
      exact (Option.some.inj H) ▸ fastEntJ_ok hf ht.1 ht.2.1 ht.2.2.1
        ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
    next => contradiction
  · simp [fastOpJ] at H
  · simp [fastOpJ] at H

def fastJet (M Q : Jet) : E → Option Jet
  | .m => some M
  | .q => some Q
  | .c v => some (constJ v)
  | .op o a b => do
    let A ← fastJet M Q a
    let B ← fastJet M Q b
    fastOpJ o A B
  | .sq a => (fastJet M Q a).map sqJ

theorem fastJet_sound {M Q J : Jet} {f g : ℝ → ℝ} {u : ℝ}
    (HM : Sem M f u) (HQ : Sem Q g u) (a : E) (H : fastJet M Q a=some J) :
    Sem J (fun t=>val (f t) (g t) a) u := by
  induction a generalizing J with
  | m => exact (Option.some.inj H) ▸ HM
  | q => exact (Option.some.inj H) ▸ HQ
  | c v => exact (Option.some.inj H) ▸ const_ok v u
  | op o a b ia ib =>
    simp only [fastJet] at H
    cases A : fastJet M Q a with
    | none => simp [A] at H
    | some X =>
      cases B : fastJet M Q b with
      | none => simp [A,B] at H
      | some Y =>
        simp only [A,B,Option.bind_some] at H
        exact fastOp_ok o (ia A) (ib B) H
  | sq a ia =>
    simp only [fastJet] at H
    cases A : fastJet M Q a with
    | none => simp [A] at H
    | some X =>
      have Eq : sqJ X=J := Option.some.inj (by simpa only [A,Option.map_some] using H)
      exact Eq ▸ sqJ_ok (ia A)

def mid (I : QInterval) : ℚ := (I.lo+I.hi)/2

/-- Sound two-axis mean-value enclosure. Anchor one mixed rectangle
axis before the second derivative bound to avoid duplicating dependency. -/
def fastCentered (f : E) (U Q : QInterval) : Option QInterval := do
  let u := mid U
  let q := mid Q
  let B ← fastJet (liftSeeds (point u) 0) (liftSeeds (point q) 0) f
  let Dx ← fastJet (liftSeeds U 1) (liftSeeds Q 0) f
  let Dy ← fastJet (liftSeeds (point u) 0) (liftSeeds Q 1) f
  return FranklV22YZIntervals.add
    (FranklV22YZIntervals.add B.val (rmul Dx.der (FranklV22YZIntervals.sub U (point u))))
    (rmul Dy.der (FranklV22YZIntervals.sub Q (point q)))

theorem midpoint_in {I : QInterval} {x : ℝ} (H : Holds I x) : Holds I (mid I:ℝ) := by
  have N : I.lo≤I.hi := by exact_mod_cast H.1.trans H.2
  have J : I.lo≤mid I ∧ mid I≤I.hi := by unfold mid; constructor <;> linarith only [N]
  exact ⟨by exact_mod_cast J.1,by exact_mod_cast J.2⟩

theorem fastCentered_sound (f : E) (U Q : QInterval) {B : QInterval} (C : fastCentered f U Q=some B)
    {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q) : Holds B (val u q f) := by
  let x := mid U
  let y := mid Q
  have HX : Holds U (x:ℝ) := midpoint_in HU
  have HY : Holds Q (y:ℝ) := midpoint_in HQ
  unfold fastCentered at C
  cases T : fastJet (liftSeeds (point x) 0) (liftSeeds (point y) 0) f with
  | none => simp [x,y,T] at C
  | some V =>
    cases R : fastJet (liftSeeds U 1) (liftSeeds Q 0) f with
    | none => simp [x,y,T,R] at C
    | some X =>
      cases S : fastJet (liftSeeds (point x) 0) (liftSeeds Q 1) f with
      | none => simp [x,y,T,R,S] at C
      | some Y =>
        simp [x,y,T,R,S] at C
        subst B
        have J := (fastJet_sound (fixed_seed (point_ok x) (0:ℝ))
          (fixed_seed (point_ok y) 0) f T).1
        obtain ⟨dx,DX,EX⟩ :=
          signed_line (fun t=>val t q f) U X.der (x:ℝ) u HX HU
            (fun t H=>(fastJet_sound (moving_seed H) (fixed_seed HQ t) f R).2)
        obtain ⟨dy,DY,EY⟩ :=
          signed_line (fun t=>val (x:ℝ) t f) Q Y.der (y:ℝ) q HY HQ
            (fun t H=>(fastJet_sound (fixed_seed (point_ok x) t) (moving_seed H) f S).2)
        have AX := rmul_ok DX (sub_ok HU (point_ok x))
        have AY := rmul_ok DY (sub_ok HQ (point_ok y))
        rw [show val u q f = (val (x:ℝ) (y:ℝ) f+dx*(u-(x:ℝ)))+dy*(q-(y:ℝ))
          by linarith only [EX,EY]]
        exact add_ok (add_ok J AX) AY

end FranklV22YZFastJet
#print axioms FranklV22YZFastJet.fastCentered_sound
