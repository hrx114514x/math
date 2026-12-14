import Suite.FranklV22YZLateSmoothPriceCoverJet

namespace FranklV22YZLateUnifiedPriceJet
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateActualRateBranchJet (sqrtI sqrtI_sound)
open FranklV22YZLateTwoRootPrice (price twoBranch)
open FranklV22YZLateSmoothPriceSeam (actual_price_seam_hasDerivAt)

theorem positive_part_square_value {U D a : ℝ} (hU : 0<U) (hD : 0<D) :
    price U D a = U*D+a^2/U-(max 0 (U*sqrt D-a))^2/U := by
  have HS : (sqrt D)^2=D := sq_sqrt hD.le
  unfold price
  by_cases H : a≤U*sqrt D
  · rw [if_pos ⟨hD,H⟩,max_eq_right (sub_nonneg.mpr H)]
    field_simp [hU.ne']
    linear_combination U^2*HS
  · rw [if_neg (fun G=>H G.2),max_eq_left (sub_nonpos.mpr (le_of_not_ge H)),zero_pow (by decide : (2:ℕ)≠0),
       zero_div,sub_zero]

noncomputable def unifiedSlope (U D DZ m a : ℝ) :=
    min U (a/sqrt D)*DZ + min 0 ((D-a^2/U^2)/m)

/-- The minimizing feasible rate is a clipped quantity. Its derivative
formula remains valid on the threshold itself; no differentiability of
an outer minimum of two priced roots is used. -/
theorem actual_price_hasUnifiedSlope {x k m a : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (M : 0<m) (A : 0<a) (D : 0<rateDifference k x) :
    HasDerivAt (fun t=>price (t/m) (rateDifference k t) a)
      (unifiedSlope (x/m) (rateDifference k x) (rateDifferenceDeriv x) m a) x := by
  let U := x/m
  let d := rateDifference k x
  let d' := rateDifferenceDeriv x
  let V := U*sqrt d
  have u0 : 0<U := div_pos X.1 M
  have sd : 0<sqrt d := sqrt_pos.2 D
  have v0 : 0<V := mul_pos u0 sd
  have hs : V^2=U^2*d := by dsimp [V]; rw [mul_pow,sq_sqrt D.le]
  change HasDerivAt _ (unifiedSlope U d d' m a) x
  rcases lt_trichotomy V a with h|h|h
  · have h1 : U≤a/sqrt d := (le_div_iff₀ sd).2 h.le
    have h2 : U^2*d<a^2 := by
      rw [←hs]
      nlinarith only [mul_pos (sub_pos.mpr h) (add_pos v0 A)]
    have h3 : (d-a^2/U^2)/m≤0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ M.le
      exact sub_nonpos.mpr ((le_div_iff₀ (pow_pos u0 2)).2 (by linarith only [h2.le]))
    have E : unifiedSlope U d d' m a = (d+x*d')/m-a^2*m/x^2 := by
      unfold unifiedSlope
      rw [min_eq_left h1,min_eq_right h3]
      dsimp [U]
      field_simp [X.1.ne',M.ne']
      <;> ring
    rw [E]
    exact price_rate_constrained_hasDerivAt X M A h2
  · have h1 : U≤a/sqrt d := (le_div_iff₀ sd).2 h.le
    have h2 : a^2=U^2*d := by rw [←h,hs]
    have E : unifiedSlope U d d' m a=U*d' := by
      unfold unifiedSlope
      rw [min_eq_left h1, h2]
      have H : (U^2*d)/U^2=d := by field_simp [u0.ne']
      rw [H,sub_self,zero_div,min_self,add_zero]
    rw [E]
    exact actual_price_seam_hasDerivAt X M A D h
  · have h1 : a/sqrt d≤U := (div_le_iff₀ sd).2 h.le
    have h2 : a^2<U^2*d := by
      rw [←hs]
      nlinarith only [mul_pos (sub_pos.mpr h) (add_pos A v0)]
    have h3 : 0≤(d-a^2/U^2)/m := by
      apply div_nonneg _ M.le
      exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos u0 2)).2 (by linarith only [h2.le]))
    have E : unifiedSlope U d d' m a=a*d'/sqrt d := by
      unfold unifiedSlope
      rw [min_eq_right h1,min_eq_left h3,add_zero]
      ring
    rw [E]
    exact price_rate_free_hasDerivAt X M A D h2

def minBox (I J : QInterval) : QInterval := ⟨min I.lo J.lo,min I.hi J.hi⟩
def maxBox (I J : QInterval) : QInterval := ⟨max I.lo J.lo,max I.hi J.hi⟩

theorem minBox_ok {I J : QInterval} {a b : ℝ} (H : Holds I a) (K : Holds J b) :
    Holds (minBox I J) (min a b) := by
  unfold Holds minBox at *
  push_cast
  exact ⟨min_le_min H.1 K.1,min_le_min H.2 K.2⟩

theorem maxBox_ok {I J : QInterval} {a b : ℝ} (H : Holds I a) (K : Holds J b) :
    Holds (maxBox I J) (max a b) := by
  unfold Holds maxBox at *
  push_cast
  exact ⟨max_le_max H.1 K.1,max_le_max H.2 K.2⟩

def unifiedValueBox (U A D Y : QInterval) : QInterval :=
  let B := maxBox (point 0) (sub (rmul U Y) A)
  sub (add (rmul U D) (rdiv (sqI A) U)) (rdiv (sqI B) U)

def unifiedSlopeBox (M U A D DZ Y : QInterval) : QInterval :=
  add (rmul (minBox U (rdiv A Y)) DZ)
    (minBox (point 0) (rdiv (sub D (rdiv (sqI A) (sqI U))) M))

theorem unifiedValueBox_sound {U A D Y : QInterval} {u a d : ℝ}
    (HU : Holds U u) (HA : Holds A a) (HD : Holds D d) (HY : Holds Y (sqrt d))
    (u0 : 0<U.lo) (d0 : 0<D.lo) :
    Holds (unifiedValueBox U A D Y) (price u d a) := by
  have H0 : Holds (point 0) (0:ℝ) := by simpa only [Rat.cast_zero] using point_ok 0
  have HB := maxBox_ok H0 (sub_ok (rmul_ok HU HY) HA)
  rw [positive_part_square_value (posH HU u0) (posH HD d0)]
  exact sub_ok (add_ok (rmul_ok HU HD) (rdiv_ok (sqI_ok HA) HU u0))
    (rdiv_ok (sqI_ok HB) HU u0)

theorem unifiedSlopeBox_sound {M U A D DZ Y : QInterval} {m u a d d' : ℝ}
    (HM : Holds M m) (HU : Holds U u) (HA : Holds A a) (HD : Holds D d)
    (HZ : Holds DZ d') (HY : Holds Y (sqrt d))
    (m0 : 0<M.lo) (u2 : 0<(sqI U).lo) (y0 : 0<Y.lo) :
    Holds (unifiedSlopeBox M U A D DZ Y) (unifiedSlope u d d' m a) := by
  have H0 : Holds (point 0) (0:ℝ) := by simpa only [Rat.cast_zero] using point_ok 0
  exact add_ok (rmul_ok (minBox_ok HU (rdiv_ok HA HY y0)) HZ)
    (minBox_ok H0 (rdiv_ok (sub_ok HD (rdiv_ok (sqI_ok HA) (sqI_ok HU) u2)) HM m0))

def unifiedPriceJet (M A X D DZ : QInterval) : Option (QInterval×QInterval) := do
  let U := rdiv X M
  if 0<M.lo ∧ 0<U.lo ∧ 0<(sqI U).lo ∧ 0<A.lo ∧ 0<D.lo then
    let Y ← sqrtI D
    if 0<Y.lo then
      return (unifiedValueBox U A D Y,unifiedSlopeBox M U A D DZ Y)
    else none
  else none

theorem unifiedPriceJet_sound {M A X D DZ P DP : QInterval} {m a x k : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1)
    (E : unifiedPriceJet M A X D DZ=some (P,DP)) :
    Holds P (price (x/m) (rateDifference k x) a) ∧
    ∃ d, Holds DP d ∧ HasDerivAt (fun t=>price (t/m) (rateDifference k t) a) d x := by
  unfold unifiedPriceJet at E
  dsimp only at E
  split at E
  · next L =>
    obtain ⟨pm,pu,pu2,pa,pd⟩ := L
    cases S : sqrtI D with
    | none=>simp [S] at E
    | some Y =>
      rw [S] at E
      change (if 0<Y.lo then
        some (unifiedValueBox (rdiv X M) A D Y,unifiedSlopeBox M (rdiv X M) A D DZ Y)
        else none)=some (P,DP) at E
      split at E
      · next py =>
        injection E with EQ
        cases EQ
        have IU := rdiv_ok HX HM pm
        have IY := sqrtI_sound HD S
        exact ⟨unifiedValueBox_sound IU HA HD IY pu pd,
          _,unifiedSlopeBox_sound HM IU HA HD HZ IY pm pu2 py,
          actual_price_hasUnifiedSlope X0 (posH HM pm) (posH HA pa) (posH HD pd)⟩
      · contradiction
  · contradiction

end FranklV22YZLateUnifiedPriceJet
#print axioms FranklV22YZLateUnifiedPriceJet.actual_price_hasUnifiedSlope
#print axioms FranklV22YZLateUnifiedPriceJet.unifiedPriceJet_sound
