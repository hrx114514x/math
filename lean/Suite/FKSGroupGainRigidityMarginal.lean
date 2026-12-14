import Suite.FKSGroupGainRigidityInitial

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
noncomputable section

/-- Strong rank-three-or-more point cap for the actual minimizing
measure: both endpoints of the forbidden interval violate the
stationary diagonal inequality, and so does the whole interval. -/
theorem gain_point_bound_from_diagonal (k g A d t p : ℝ)
    (hk : 3 ≤ k) (hg : 0 ≤ g) (hAk : 1+A=k*g) (hAg : A=g*(1-1/k))
    (hA : 0 ≤ A) (hA' : A ≤ 2/7) (hAd : A≤d) (hd : d ≤ A+2*t)
    (ht : 0≤t) (ht' : t ≤ 1/1000000) (hp : p≤3/4)
    (hdiag : p*(1-p/(1+d))≤d) : p≤g+10*t := by
  have hd0 : 0≤d := hA.trans hAd
  have hden : 0<1+d := by linarith only [hd0]
  have hk0 : 0<k := by linarith only [hk]
  have hka : 0<1+A := by linarith only [hA]
  have hgk : g/(1+A)=1/k := by
    rw [hAk]
    field_simp [hk0.ne',show g ≠ 0 from fun H=>by rw [H,mul_zero] at hAk; linarith only [hAk,hka]]
    ring
  have hgd : g/(1+d)≤1/k := (div_le_div_of_nonneg_left hg hka (by linarith only [hAd])).trans_eq hgk
  have hgsmall : 1/k≤1/3 := by
    apply (div_le_iff₀ hk0).mpr
    linarith only [hk]
  have hG : A≤g*(1-g/(1+d)) := by
    rw [hAg]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hgd 1) hg
  have htdiv : 10*t/(1+d)≤10*t := by
    exact div_le_self (by positivity) (by linarith only [hd0])
  have hu : 1/4≤1-((g+10*t)+g)/(1+d) := by
    rw [show (g+10*t+g)/(1+d)=2*(g/(1+d))+10*t/(1+d) by ring]
    linarith only [hgd,hgsmall,htdiv,ht']
  have huDiff : (g+10*t)*(1-(g+10*t)/(1+d))≥A+(5/2)*t := by
    have hprod := mul_le_mul_of_nonneg_left hu (show 0≤10*t by positivity)
    have heq : (g+10*t)*(1-(g+10*t)/(1+d)) =
        g*(1-g/(1+d)) + 10*t*(1-((g+10*t)+g)/(1+d)) := by ring
    rw [heq]
    linarith only [hG,hprod]
  have hend : (3/4)*(1-(3/4)/(1+d)) > d := by
    have hdhi : d≤29/100 := by linarith only [hd,hA',ht']
    have hp := mul_le_mul_of_nonneg_right hdhi hd0
    have H : d*(1+d) < (3/4)*(1+d-3/4) := by nlinarith only [hp,hdhi]
    have E : (3/4)*(1-(3/4)/(1+d))*(1+d)=(3/4)*(1+d-3/4) := by
      field_simp [hden.ne'] <;> ring
    apply lt_of_mul_lt_mul_right _ hden.le
    rw [E]
    exact H
  by_contra hneg
  have hbad : g+10*t<p := lt_of_not_ge hneg
  by_cases hdeg : p=3/4
  · rw [hdeg] at hdiag
    linarith only [hdiag,hend]
  have hul : g+10*t<3/4 := hbad.trans_le hp
  have huD : d ≤ (g+10*t)*(1-(g+10*t)/(1+d)) := by
    linarith only [huDiff,hd,ht]
  let a := (3/4-p)/(3/4-(g+10*t))
  let b := (p-(g+10*t))/(3/4-(g+10*t))
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hul.le)
  have hb : 0<b := div_pos (sub_pos.mpr hbad) (sub_pos.mpr hul)
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div]
    apply (div_eq_iff (sub_pos.mpr hul).ne').mpr
    ring
  have hx : a*(g+10*t)+b*(3/4)=p := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (div_eq_iff (sub_pos.mpr hul).ne').mpr
    ring
  have Hs : 0≤a*b*((3/4)-(g+10*t))^2/(1+d) := by positivity
  have Hident : p*(1-p/(1+d)) =
      a*((g+10*t)*(1-(g+10*t)/(1+d)))+b*((3/4)*(1-(3/4)/(1+d)))+
      a*b*((3/4)-(g+10*t))^2/(1+d) := by
    rw [← hx]
    have ha' : a=1-b := by linarith only [hab]
    have H :
        (a*(g+10*t)+b*(3/4))*(1-(a*(g+10*t)+b*(3/4))/(1+d)) =
        a*((g+10*t)*(1-(g+10*t)/(1+d)))+b*((3/4)*(1-(3/4)/(1+d)))+
        a*b*((3/4)-(g+10*t))^2/(1+d) := by
      rw [ha']
      ring
    exact H
  rw [Hident] at hdiag
  have H1 := mul_le_mul_of_nonneg_left huD ha
  have H2 := mul_lt_mul_of_pos_left hend hb
  have H3 : a*d+b*d=d := by rw [← add_mul,hab,one_mul]
  linarith only [hdiag,Hs,H1,H2,H3]

#print axioms gain_point_bound_from_diagonal
end
end FKS
