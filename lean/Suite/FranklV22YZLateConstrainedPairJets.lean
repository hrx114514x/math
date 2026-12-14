import Suite.FranklV22YZLateBothConstrainedSmallRate
import Suite.FranklV22YZLateFittedDySign
import Suite.FranklV22YZLateUnifiedPriceJet

namespace FranklV22YZLateConstrainedPairJets
open Real Set Filter
open scoped Topology
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateBothConstrainedSmallRate
open FranklV22YZLateActualHighEdgeConstrained
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateActualPairDerivative (coordDerivative)
open FranklV22YZLateActualPriceBranchDerivative (rateDifference_hasDerivAt)
open FranklV22YZLateUnifiedPriceJet (minBox minBox_ok)
open FranklV22YZEarlyTangent (A0)

def secondSq (M T Δ : QInterval) : QInterval :=
  sub (sqI T) (rdiv (rmul Δ (point 0.09)) (sqI M))

def smallValue (AI G M K T Δ E X XX : QInterval) : Option QInterval :=
  let D := sub XX K
  let U := rdiv X M
  let R := secondSq M T Δ
  if 0<M.lo ∧ 0<X.lo ∧ 0<T.lo ∧ 0<(sqI M).lo ∧ 0<(rmul M X).lo ∧
      0<R.lo ∧ (rmul (sqI U) D).hi≤(sqI T).lo ∧ (rmul (sqI U) D).hi≤R.lo then
    let corr := minBox (point 0) (sub (rdiv Δ M) (rdiv (rmul Δ (point 0.09)) (rmul M X)))
    let P := add (add (rmul U D) (rdiv (rmul (sqI T) M) X)) corr
    some (add (add (rmul AI XX) (rmul G P)) (rdiv (rmul E M) X))
  else none

theorem smallValue_sound {AI G M K T Δ E X XX F : QInterval} {a γ m k τ δ η x : ℝ}
    (HA : Holds AI a) (HG : Holds G γ) (HM : Holds M m) (HK : Holds K k)
    (HT : Holds T τ) (HΔ : Holds Δ δ) (HE : Holds E η)
    (HX : Holds X x) (HXX : Holds XX (A0 (x*x))) (H : smallValue AI G M K T Δ E X XX=some F) :
    Holds F (atomicSite a γ m k τ δ 0 η x) := by
  unfold smallValue at H
  dsimp only at H
  split at H
  · next data =>
    obtain ⟨hm,hx,ht,hm2,hmx,hs,hc₁,hc₂⟩ := data
    injection H with HH
    subst F
    have D := sub_ok HXX HK
    have U := rdiv_ok HX HM hm
    have T2 := sqI_ok HT
    have B : Holds (point (0.09:ℚ)) (0.09:ℝ) := by simpa only [Rat.cast_ofScientific] using point_ok 0.09
    have Z : Holds (point 0) (0:ℝ) := by simpa only [Rat.cast_zero] using point_ok 0
    have S := sub_ok T2 (rdiv_ok (rmul_ok HΔ B) (sqI_ok HM) hm2)
    have P := rmul_ok (sqI_ok U) D
    have Gf := both_constrained_exact_small_rate (posH HX hx) (posH HM hm) (posH HT ht)
      (posH S hs)
      (P.2.trans ((Rat.cast_le.mpr hc₁).trans T2.1))
      (P.2.trans ((Rat.cast_le.mpr hc₂).trans S.1))
    have Corr := minBox_ok Z (sub_ok (rdiv_ok HΔ HM hm)
      (rdiv_ok (rmul_ok HΔ B) (rmul_ok HM HX) hmx))
    have PP := add_ok (add_ok (rmul_ok U D) (rdiv_ok (rmul_ok T2 HM) HX hx)) Corr
    unfold atomicSite
    rw [Gf,zero_mul,sub_zero]
    exact add_ok (add_ok (rmul_ok HA HXX) (rmul_ok HG PP)) (rdiv_ok (rmul_ok HE HM) HX hx)
  · contradiction

def largeJet (AI G M K T Δ E Y YY DYY : QInterval) : Option (QInterval×QInterval) :=
  let D := sub YY K
  if 0<M.lo ∧ (0.09:ℚ)<Y.lo ∧ 0<(sqI Y).lo ∧ D.hi<0 ∧ 0≤Δ.lo ∧
      0<(sqI M).lo ∧ 0≤(secondSq M T Δ).lo then
    let d := rmul (rmul (point 2) Y) DYY
    let S := add (add (rmul AI YY) (rmul G (add (rmul (rdiv Y M) D) (rdiv (rmul (sqI T) M) Y))))
      (rdiv (rmul E M) Y)
    let DS := sub (add (rmul AI d) (rmul G
      (sub (rdiv (add D (rmul Y d)) M) (rdiv (rmul (sqI T) M) (sqI Y)))))
      (rdiv (rmul E M) (sqI Y))
    some (S,DS)
  else none

theorem largeJet_sound {AI G M K T Δ E Y YY DYY F DF : QInterval} {a γ m k τ δ η y : ℝ}
    (HA : Holds AI a) (HG : Holds G γ) (HM : Holds M m) (HK : Holds K k)
    (HT : Holds T τ) (HΔ : Holds Δ δ) (HE : Holds E η)
    (HY : Holds Y y) (HYY : Holds YY (A0 (y*y))) (HDYY : Holds DYY (coordDerivative (y*y)))
    (Y0 : y∈Ioo (0:ℝ) 1) (H : largeJet AI G M K T Δ E Y YY DYY=some (F,DF)) :
    Holds F (atomicSite a γ m k τ δ 0 η y) ∧
      ∃ d,Holds DF d ∧ HasDerivAt (atomicSite a γ m k τ δ 0 η) d y := by
  unfold largeJet at H
  dsimp only at H
  split at H
  · next data =>
    obtain ⟨hm,hy,hy2,hD,hd,hm2,hs⟩ := data
    injection H with HH
    cases HH
    have B : Holds (point (0.09:ℚ)) (0.09:ℝ) := by simpa only [Rat.cast_ofScientific] using point_ok 0.09
    have S := sub_ok (sqI_ok HT) (rdiv_ok (rmul_ok HΔ B) (sqI_ok HM) hm2)
    have root := (Rat.cast_nonneg.mpr hs).trans S.1
    have δ0 := (Rat.cast_nonneg.mpr hd).trans HΔ.1
    have M0 := posH HM hm
    have hyR : (0.09:ℝ)<(Y.lo:ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr hy
    have Yp : (0.09:ℝ)<y := hyR.trans_le HY.1
    have HYp : 0<Y.lo := (by norm_num : (0:ℚ)<0.09).trans hy
    have D := sub_ok HYY HK
    have D0 := D.2.trans_lt (Rat.cast_lt_zero.mpr hD)
    have Eq := constrained_site_eq_original (α:=a) (γ:=γ) (β:=0) (η:=η) M0 Yp.le (sub_nonpos.mp D0.le) δ0 root
    have val := add_ok (add_ok (rmul_ok HA HYY) (rmul_ok HG
      (add_ok (rmul_ok (rdiv_ok HY HM hm) D) (rdiv_ok (rmul_ok (sqI_ok HT) HM) HY HYp))))
      (rdiv_ok (rmul_ok HE HM) HY HYp)
    have I2 : Holds (point 2) (2:ℝ) := by simpa only [Rat.cast_ofNat] using point_ok 2
    have DD := rmul_ok (rmul_ok I2 HY) HDYY
    have de := sub_ok (add_ok (rmul_ok HA DD) (rmul_ok HG
      (sub_ok (rdiv_ok (add_ok D (rmul_ok HY DD)) HM hm)
        (rdiv_ok (rmul_ok (sqI_ok HT) HM) (sqI_ok HY) hy2))))
      (rdiv_ok (rmul_ok HE HM) (sqI_ok HY) hy2)
    rw [Eq]
    refine ⟨by simpa only [constrainedSite,zero_mul,sub_zero] using val,_,de,?_⟩
    have Z := derivative_of_constrained_site (α:=a) (γ:=γ) (k:=k) (τ:=τ) (β:=0) (η:=η) Y0 M0
    have pD := (rateDifference_hasDerivAt (k:=k) Y0).continuousAt
    have strictD : ∀ᶠ t in 𝓝 y, A0 (t*t)-k<0 := pD.eventually_lt continuousAt_const D0
    have strictY : ∀ᶠ t in 𝓝 y, (0.09:ℝ)<t := eventually_gt_nhds Yp
    have hE : atomicSite a γ m k τ δ 0 η =ᶠ[𝓝 y] constrainedSite a γ m k τ 0 η := by
      filter_upwards [strictD,strictY] with t dt yt
      exact constrained_site_eq_original M0 yt.le (sub_nonpos.mp dt.le) δ0 root
    convert Z.congr_of_eventuallyEq hE using 1
    ring
  · contradiction

end FranklV22YZLateConstrainedPairJets
#print axioms FranklV22YZLateConstrainedPairJets.smallValue_sound
#print axioms FranklV22YZLateConstrainedPairJets.largeJet_sound
