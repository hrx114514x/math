import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklS31TwoRateWeight

namespace FranklS31TightRowOne
open FranklS31Directed
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklS31FeatureGram
open FranklV22YZEarlyTangent (A0 A0_derivative)
open Set Real

def env (q x y : ℝ) : Nat→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0
noncomputable def score (q x y : ℝ) := stress.real (env q x y)

noncomputable def wgt (q x y : ℝ) := (A0 q-A0 y)/(A0 x-A0 y)
def fixedBase : E :=
    (constantAtSourceMean+C (-0.27940238638))/z+
    M+C 0.87125+C 0.78112610634+energy*(k-sq tau)-eta-
    Expr.join (price (C 0.094)) (price (C 0.113))
def entropyB : E := 2*M-entropyPrice/m
def firstSite : E := site (.coord 1) (commonLow (.coord 1))
def secondSite : E := site (.coord 2) (commonHigh (.coord 2))

theorem fixed_eval (q x y : ℝ) :
    (fixed (.coord 0)).real (env q x y) =
      fixedBase.real (env 0 x y)+entropyB.real (env 0 x y)*A0 q := by
  change (fixed (.coord 0)).real (env q x y) =
    fixedBase.real (env q x y)+entropyB.real (env q x y)*A0 q
  unfold fixed fixedBase entropyB
  simp only [sub_real,add_real,mul_real,div_real,A0_real,Expr.real,env]
  ring

theorem score_formula (q x y : ℝ) :
    let e := env 0 x y
    let w := wgt q x y
    let A := fixedBase.real e+entropyB.real e*A0 y+secondSite.real e
    let B := entropyB.real e*(A0 x-A0 y)+firstSite.real e-secondSite.real e
    A0 x≠A0 y →
    score q x y=z.real e*(A+B*w+w*(1-w)*gram x y+
      reciprocalPoly s31HighN (0.0099923:ℝ)
        (w*rateFeature x+(1-w)*rateFeature y-0.1035)) := by
  dsimp only
  intro hn
  unfold score
  rw [stress_matches_source_components]
  simp only [env,fixed_eval]
  have wz : wgt q x y*(A0 x-A0 y)=A0 q-A0 y := by
    unfold wgt
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  change z.real (env 0 x y)*(
    fixedBase.real (env 0 x y)+entropyB.real (env 0 x y)*A0 q+
      wgt q x y*firstSite.real (env 0 x y)+(1-wgt q x y)*secondSite.real (env 0 x y)+
      wgt q x y*(1-wgt q x y)*gram x y+
      reciprocalPoly s31HighN (0.0099923:ℝ)
        (wgt q x y*rateFeature x+(1-wgt q x y)*rateFeature y-0.1035))=_
  rw [show A0 q=A0 y+wgt q x y*(A0 x-A0 y) by linarith only [wz]]
  ring

theorem stress_pair_full_q_range
    {x y q : ℝ} (hx : x∈Set.Icc (0.763939999:ℝ) 0.763940001)
    (hy : y∈Set.Icc (0.936219999:ℝ) 0.936220001)
    (hq : q∈Set.Icc (0.85248:ℝ) 0.8556)
    :
    (0.0065:ℝ)≤score q x y := by
  have anti : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun a ha=>(A0_derivative a ha).continuousAt.continuousWithinAt
    · intro a ha
      have ha' := interior_subset ha
      rw [(A0_derivative a ha').deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos ha'.1 _)
      exact log_neg (sub_pos.mpr ha'.2) (by linarith only [ha'.1])
  have xI : x∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.763939999).trans_le hx.1,hx.2.trans_lt (by norm_num)⟩
  have yI : y∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.936219999).trans_le hy.1,hy.2.trans_lt (by norm_num)⟩
  have hd : A0 x≠A0 y := ne_of_gt (anti xI yI (by linarith only [hx.2,hy.1]))
  have fitL : ∀ i,(cover i).Holds (env 0.85248 x y i) := by
    intro i
    rcases i with _| i
    · norm_num [cover,env,Box.Holds]
    rcases i with _| i
    · simpa [cover,env,Box.Holds] using hx
    rcases i with _| i
    · simpa [cover,env,Box.Holds] using hy
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  have fitR : ∀ i,(rightCover i).Holds (env 0.8556 x y i) := by
    intro i
    rcases i with _| i
    · norm_num [rightCover,env,Box.Holds]
    rcases i with _| i
    · simpa [rightCover,env,Box.Holds] using hx
    rcases i with _| i
    · simpa [rightCover,env,Box.Holds] using hy
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  let e := env 0 x y
  let A := fixedBase.real e+entropyB.real e*A0 y+secondSite.real e
  let B := entropyB.real e*(A0 x-A0 y)+firstSite.real e-secondSite.real e
  let F := fun w => A+B*w+w*(1-w)*gram x y+
      reciprocalPoly s31HighN (0.0099923:ℝ)
        (w*rateFeature x+(1-w)*rateFeature y-0.1035)
  have hz : 0<z.real e := by rw [z,sq,mul_real,m,rat_real]; norm_num
  have hL : (0.0065:ℝ)/z.real e≤F (wgt 0.85248 x y) := by
    have H := stress_box_lower (env 0.85248 x y) fitL
    change (69/10000:ℝ)≤score 0.85248 x y at H
    rw [score_formula _ _ _ hd] at H
    apply (div_le_iff₀ hz).2
    rw [mul_comm]
    exact (by norm_num : (0.0065:ℝ)≤69/10000).trans H
  have hR : (0.0065:ℝ)/z.real e≤F (wgt 0.8556 x y) := by
    have H := right_stress_box_lower (env 0.8556 x y) fitR
    change (65/10000:ℝ)≤score 0.8556 x y at H
    rw [score_formula _ _ _ hd] at H
    apply (div_le_iff₀ hz).2
    rw [mul_comm]
    exact (by norm_num : (0.0065:ℝ)≤65/10000).trans H
  have pL : (0.85248:ℝ)∈Set.Ioo (0:ℝ) 1 := by norm_num [Set.mem_Ioo]
  have pR : (0.8556:ℝ)∈Set.Ioo (0:ℝ) 1 := by norm_num [Set.mem_Ioo]
  have pQ : q∈Set.Ioo (0:ℝ) 1 :=
    ⟨pL.1.trans_le hq.1,hq.2.trans_lt pR.2⟩
  have hM := anti.antitoneOn
  have eL := hM pL pQ hq.1
  have eR := hM pQ pR hq.2
  have hx' : x∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.763939999).trans_le hx.1,
    hx.2.trans (by norm_num)⟩
  have hy' : y∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.936219999).trans_le hy.1,
    hy.2.trans (by norm_num)⟩
  have hmid : ∃ t∈Set.Icc (0:ℝ) 1,
      A0 q=t*A0 0.85248+(1-t)*A0 0.8556 := by
    by_cases he : A0 (0.85248:ℝ)=A0 (0.8556:ℝ)
    · refine ⟨0,by norm_num [Set.mem_Icc],?_⟩
      simp only [zero_mul,sub_zero,one_mul,zero_add]
      linarith only [eL,eR,he]
    · have hp : 0<A0 (0.85248:ℝ)-A0 (0.8556:ℝ) := by
        exact sub_pos.mpr ((eR.trans eL).lt_of_ne (fun h=>he h.symm))
      let t := (A0 q-A0 (0.8556:ℝ))/(A0 (0.85248:ℝ)-A0 (0.8556:ℝ))
      refine ⟨t,⟨div_nonneg (sub_nonneg.mpr eR) hp.le,?_⟩,?_⟩
      · apply (div_le_iff₀ hp).2
        linarith only [eL]
      · dsimp [t]
        field_simp [hp.ne']
        ring
  obtain ⟨t,ht,he⟩ := hmid
  have hw : wgt q x y=t*wgt 0.85248 x y+(1-t)*wgt 0.8556 x y := by
    unfold wgt
    rw [he]
    ring
  have L : (0.0065:ℝ)/z.real e≤F (wgt q x y) :=
    FranklS31TwoRateWeight.two_rate_endpoint_floor hx' hy' ht hw hL hR
  rw [score_formula _ _ _ hd]
  exact (mul_comm (F (wgt q x y)) (z.real e)).symm ▸ (div_le_iff₀ hz).1 L

end FranklS31TightRowOne
#print axioms FranklS31TightRowOne.stress_pair_full_q_range
