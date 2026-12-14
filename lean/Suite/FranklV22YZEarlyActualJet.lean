import Suite.FranklV22YZEarlyOrientationTile
import Mathlib.Analysis.Calculus.MeanValue

namespace FranklV22YZEarlyActualJet
open FranklV22YZIntervals FranklV22YZPlaneIntervals FranklV22ShiftRatEntropy
open FranklV22ShiftEntropyConcave FranklV22YZEarlyOrientationTile
open Real
set_option maxHeartbeats 1800000

private theorem weaken {a b : QInterval} {x : ℝ} (H : Holds a x)
    (lo : b.lo ≤ a.lo) (hi : a.hi ≤ b.hi) : Holds b x :=
  ⟨(Rat.cast_le.mpr lo).trans H.1, H.2.trans (Rat.cast_le.mpr hi)⟩

private def hbox (a : QInterval) : QInterval :=
  ⟨min (Hlo a.lo) (Hlo a.hi),
    if a.hi ≤ 1/2 then Hhi a.hi else if 1/2 ≤ a.lo then Hhi a.lo
    else FranklV22ShiftRatLog.upper 2⟩

private theorem hbox_ok {a : QInterval} {x : ℝ} (H : Holds a x)
    (a0 : 0≤a.lo) (a1 : a.hi≤1) (l : valid a.lo) (r : valid a.hi) :
    Holds (hbox a) (h x) := by
  have bounds := h_closed_interval_bounds (a.lo:ℝ) x (a.hi:ℝ)
    (Rat.cast_nonneg.mpr a0) H.1 H.2 (by exact_mod_cast a1)
  have L := bounded_h _ l
  have R := bounded_h _ r
  constructor
  · change ((min (Hlo a.lo) (Hlo a.hi):ℚ):ℝ) ≤ h x
    push_cast
    exact (min_le_min L.1 R.1).trans bounds.1
  · change h x ≤ ((if a.hi ≤ 1/2 then Hhi a.hi else if 1/2 ≤ a.lo then Hhi a.lo
       else FranklV22ShiftRatLog.upper 2 : ℚ):ℝ)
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
          (by simpa using (FranklV22ShiftRatLog.directed_log 2 (by decide) nn).2)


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

private theorem max_ok {a b : QInterval} {x y : ℝ} (aH : Holds a x) (bH : Holds b y) :
    Holds ⟨max a.lo b.lo,max a.hi b.hi⟩ (max x y) := by
  unfold Holds
  push_cast
  exact ⟨max_le_max aH.1 bH.1,max_le_max aH.2 bH.2⟩
private theorem min_ok {a b : QInterval} {x y : ℝ} (aH : Holds a x) (bH : Holds b y) :
    Holds ⟨min a.lo b.lo,min a.hi b.hi⟩ (min x y) := by
  unfold Holds
  push_cast
  exact ⟨min_le_min aH.1 bH.1,min_le_min aH.2 bH.2⟩


structure Jet where
  val : QInterval
  der : QInterval

def Sem (J : Jet) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  Holds J.val (f t) ∧ ∃ d, Holds J.der d ∧ HasDerivAt f d t

def Rnd (J : Jet) : Jet := ⟨roundBox J.val, roundBox J.der⟩

theorem rnd_ok {J : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem J f t) :
    Sem (Rnd J) f t := by
  obtain ⟨v,d,p,h⟩ := H
  exact ⟨roundBox_ok v,d,roundBox_ok p,h⟩

def addJ (A B : Jet) : Jet := ⟨add A.val B.val,add A.der B.der⟩
def subJ (A B : Jet) : Jet := ⟨sub A.val B.val,sub A.der B.der⟩
def rmul (A B : QInterval) : QInterval := roundBox (mul A B)
def rdiv (A B : QInterval) : QInterval := rmul A (roundBox (inv B))
def encloseConst (k : ℚ) : QInterval := roundBox (point k)

theorem encloseConst_ok (k : ℚ) : Holds (encloseConst k) (k : ℝ) :=
  roundBox_ok (point_ok k)

theorem rmul_ok {A B : QInterval} {x y : ℝ} (HX : Holds A x) (HY : Holds B y) :
    Holds (rmul A B) (x*y) := roundBox_ok (mul_ok HX HY)

theorem rdiv_ok {A B : QInterval} {x y : ℝ} (HX : Holds A x) (HY : Holds B y)
    (lo : 0<B.lo) : Holds (rdiv A B) (x/y) := by
  simpa only [div_eq_mul_inv,one_mul,rdiv] using (rmul_ok HX (roundBox_ok (inv_ok HY lo)))

def mulJ (A B : Jet) : Jet :=
  ⟨rmul A.val B.val,add (rmul A.der B.val) (rmul A.val B.der)⟩
def divJ (A B : Jet) : Jet :=
  let V := rdiv A.val B.val
  ⟨V,rdiv (sub A.der (rmul V B.der)) B.val⟩
def logJ (A : Jet) : Jet := ⟨roundBox (logQ A.val),rdiv A.der A.val⟩
def compI (A : QInterval) : QInterval := sub (point 1) A
def oddsI (A : QInterval) : QInterval := rdiv (compI A) A
def entJ (A : Jet) : Jet := ⟨roundBox (hbox A.val),rmul (roundBox (logQ (oddsI A.val))) A.der⟩

theorem addJ_ok {A B : Jet} {f g : ℝ → ℝ} {t : ℝ}
    (H : Sem A f t) (K : Sem B g t) :
    Sem (addJ A B) (fun z => f z + g z) t := by
  obtain ⟨v,d,p,h⟩ := H
  obtain ⟨w,e,q,k⟩ := K
  exact ⟨add_ok v w,d+e,add_ok p q,h.add k⟩

theorem subJ_ok {A B : Jet} {f g : ℝ → ℝ} {t : ℝ}
    (H : Sem A f t) (K : Sem B g t) :
    Sem (subJ A B) (fun z => f z - g z) t := by
  obtain ⟨v,d,p,h⟩ := H
  obtain ⟨w,e,q,k⟩ := K
  exact ⟨sub_ok v w,d-e,sub_ok p q,h.sub k⟩

theorem mulJ_ok {A B : Jet} {f g : ℝ → ℝ} {t : ℝ}
    (H : Sem A f t) (K : Sem B g t) :
    Sem (mulJ A B) (fun z => f z * g z) t := by
  obtain ⟨v,d,p,h⟩ := H
  obtain ⟨w,e,q,k⟩ := K
  exact ⟨rmul_ok v w,d*g t+f t*e,add_ok (rmul_ok p w) (rmul_ok v q),h.mul k⟩

theorem posH {A : QInterval} {x : ℝ} (h : Holds A x) (hp : 0<A.lo) :
    0 < x := (Rat.cast_pos.mpr hp).trans_le h.1

theorem divJ_ok {A B : Jet} {f g : ℝ → ℝ} {t : ℝ}
    (H : Sem A f t) (K : Sem B g t)
    (lo : 0<B.val.lo) :
    Sem (divJ A B) (fun z => f z / g z) t := by
  obtain ⟨v,d,p,h⟩ := H
  obtain ⟨w,e,q,k⟩ := K
  have V := rdiv_ok v w lo
  have gn : g t ≠ 0 := (posH w lo).ne'
  refine ⟨V,(d-(f t/g t)*e)/(g t),rdiv_ok (sub_ok p (rmul_ok V q)) w lo,?_⟩
  convert h.div k gn using 1
  rw [pow_two]
  field_simp [gn]

def sqI (A : QInterval) : QInterval :=
  if 0 ≤ A.lo then ⟨A.lo^2,A.hi^2⟩
  else if A.hi ≤ 0 then ⟨A.hi^2,A.lo^2⟩ else ⟨0,max (A.lo^2) (A.hi^2)⟩

def sqJ (A : Jet) : Jet :=
  ⟨roundBox (sqI A.val),rmul (mul (point 2) A.val) A.der⟩

theorem sqI_ok {A : QInterval} {x : ℝ} (H : Holds A x) : Holds (sqI A) (x^2) := by
  unfold sqI
  split
  next hp =>
    have l0 : (0:ℝ) ≤ A.lo := Rat.cast_nonneg.mpr hp
    simp only [Holds, Rat.cast_pow]
    exact ⟨pow_le_pow_left₀ l0 H.1 _,pow_le_pow_left₀ (l0.trans H.1) H.2 _⟩
  next hn =>
    split
    next hp =>
      have r0 : (A.hi:ℝ) ≤ 0 := Rat.cast_nonpos.mpr hp
      simp only [Holds, Rat.cast_pow]
      constructor
      · nlinarith only [H.2,r0, mul_nonneg (sub_nonneg.mpr H.2)
          (show 0 ≤ -(x+(A.hi:ℝ)) by linarith [H.2])]
      · nlinarith only [H.1,H.2,r0,mul_nonneg (sub_nonneg.mpr H.1)
          (show 0 ≤ -(x+(A.lo:ℝ)) by linarith [H.1,H.2])]
    next hp =>
      simp only [Holds,Rat.cast_zero,Rat.cast_max,Rat.cast_pow]
      refine ⟨sq_nonneg _,?_⟩
      by_cases hx : 0 ≤ x
      · exact (pow_le_pow_left₀ hx H.2 _).trans (le_max_right _ _)
      · apply le_trans _ (le_max_left _ _)
        nlinarith only [H.1,hx,mul_nonneg (sub_nonneg.mpr H.1)
          (show 0 ≤ -(x+(A.lo:ℝ)) by linarith [H.1])]

theorem sqJ_ok {A : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem A f t) :
    Sem (sqJ A) (fun z => (f z)^2) t := by
  obtain ⟨v,d,p,h⟩ := H
  have p2 : Holds (point 2) (2:ℝ) := by simpa using (point_ok (2:ℚ))
  refine ⟨roundBox_ok (sqI_ok v),2*f t*d,rmul_ok (mul_ok p2 v) p,?_⟩
  simpa using h.pow 2

theorem logJ_ok {A : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem A f t)
    (lo : validLog A.val.lo) (hi : validLog A.val.hi) :
    Sem (logJ A) (fun z => log (f z)) t := by
  obtain ⟨v,d,p,h⟩ := H
  refine ⟨roundBox_ok (log_ok v lo.1 hi.1 lo.2 hi.2),d/f t,rdiv_ok p v lo.1,?_⟩
  simpa [div_eq_mul_inv, mul_comm] using h.log (posH v lo.1).ne'

theorem entJ_ok {A : Jet} {f : ℝ → ℝ} {t : ℝ} (H : Sem A f t)
    (lo : 0<A.val.lo) (hi : A.val.hi<1) (vLo : valid A.val.lo) (vHi : valid A.val.hi)
    (lOdds : validLog (oddsI A.val).lo) (hOdds : validLog (oddsI A.val).hi) :
    Sem (entJ A) (fun z => h (f z)) t := by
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
  have HL := log_ok HX lOdds.1 hOdds.1 lOdds.2 hOdds.2
  refine ⟨roundBox_ok (hbox_ok v lo.le hi.le vLo vHi),log ((1-f t)/f t)*d,rmul_ok (roundBox_ok HL) p,?_⟩
  rw [log_div one.ne' pos.ne']
  exact HH.comp t hF

end FranklV22YZEarlyActualJet

#print axioms FranklV22YZEarlyActualJet.entJ_ok
