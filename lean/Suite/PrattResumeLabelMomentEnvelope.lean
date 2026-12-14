import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace Pratt
open MeasureTheory Set Real
open scoped Interval
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelMomentEnvelope (A : ℝ→ℝ) (d u : ℝ) : ℝ :=
  sSup ((fun t=>A t/(1+t)^d) '' Icc 0 u)

private theorem pratt_label_moment_integral_power (d u : ℝ) (hd : 0<d) (hu : 0≤u) :
    (∫ t in (0:ℝ)..u,(1+t)^d)≤(1+u)^(d+1)/(d+1) := by
  have H (t : ℝ) (ht : t∈uIcc 0 u) :
      HasDerivAt (fun x : ℝ=>(1+x)^(d+1)/(d+1)) ((1+t)^d) t := by
    have htp : 0<1+t := by have H := (uIcc_of_le hu ▸ ht).1; linarith
    have H₁ := (hasDerivAt_rpow_const (p:=d+1) (Or.inl htp.ne')).comp t ((hasDerivAt_id t).const_add 1)
    convert H₁.div_const (d+1) using 1
    simp only [id_eq,Function.comp_apply,mul_one,add_sub_cancel_right]
    exact (mul_div_cancel_left₀ _ (show d+1≠0 by linarith)).symm
  have HC : ContinuousOn (fun t : ℝ=>(1+t)^d) (uIcc 0 u) :=
    (continuousOn_const.add continuousOn_id).rpow_const
      (fun t ht=>Or.inl (by have h := (uIcc_of_le hu ▸ ht).1; change 1+t ≠ 0; linarith))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H HC.intervalIntegrable]
  exact sub_le_self _ (by positivity)

theorem pratt_label_moment_envelope_contract
    {ι : Type*} (A : ι→ℝ→ℝ) (d U₀ D a b ν : ℝ)
    (hd : 0<d) (hU₀ : 0<U₀) (hD : 0≤D) (ha : 0≤a) (hb : 0≤b) (hν : 0≤ν)
    (hContr : a*(1+1/U₀)/(1+d)+ν<1)
    (hPos : ∀ g t,0≤t→0≤A g t)
    (hBase : ∀ g t,0≤t→A g t≤D*(1+t))
    (hInt : ∀ g t,0≤t→IntervalIntegrable (A g) volume 0 t)
    (hRec : ∀ g u,U₀≤u →
      A g u≤a/u*(∫ t in (0:ℝ)..u,A g t)+
        ν*prattLabelMomentEnvelope (A g) d u*(1+u)^d + b*(1+u)^d) :
    ∃ K : ℝ,0≤K ∧ ∀ g u,0≤u→A g u≤K*(1+u)^d := by
  let ρ := a*(1+1/U₀)/(1+d)+ν
  have hρ : ρ<1 := hContr
  have hρ₀ : 0≤ρ := by unfold ρ; positivity
  let M := D*(1+U₀)
  let K := max M (b/(1-ρ))
  have hM : 0≤M := by unfold M; positivity
  refine ⟨K,hM.trans (le_max_left _ _),?_⟩
  intro g u hu
  let f (t : ℝ) := A g t/(1+t)^d
  let F (v : ℝ) := f '' Icc 0 v
  let S (v : ℝ) := prattLabelMomentEnvelope (A g) d v
  have hW₁ (t : ℝ) (ht : 0≤t) : 1≤(1+t)^d := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1≤1+t) hd.le
  have hBound (v : ℝ) : BddAbove (F v) := by
    use D*(1+v)
    rintro y ⟨t,ht,rfl⟩
    exact (div_le_self (hPos g t ht.1) (hW₁ t ht.1)).trans
      ((hBase g t ht.1).trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hD))
  have hN (v : ℝ) (hv : 0≤v) : (F v).Nonempty := ⟨f 0,⟨0,⟨le_rfl,hv⟩,rfl⟩⟩
  have hOrd (t v : ℝ) (ht : 0≤t) (htv : t≤v) : f t≤S v :=
    le_csSup (hBound v) ⟨t,⟨ht,htv⟩,rfl⟩
  have hS₀ (v : ℝ) (hv : 0≤v) : 0≤S v :=
    (div_nonneg (hPos g 0 le_rfl) (le_trans zero_le_one (hW₁ _ le_rfl))).trans (hOrd 0 v le_rfl hv)
  have hMono (v w : ℝ) (hv : 0≤v) (hvw : v≤w) : S v≤S w := by
    apply csSup_le (hN v hv)
    rintro y ⟨t,ht,rfl⟩
    exact hOrd t w ht.1 (ht.2.trans hvw)
  have hLarge (v : ℝ) (hv : U₀≤v) : f v≤ρ*S v + b := by
    have hv₀ := hU₀.trans_le hv
    have hVp : 0<(1+v)^d := Real.rpow_pos_of_pos (by linarith) _
    have hSV := hS₀ v hv₀.le
    have HInt : (∫ t in (0:ℝ)..v,A g t)≤S v*((1+v)^(d+1)/(d+1)) := by
      have Hc : ContinuousOn (fun t : ℝ=>S v*(1+t)^d) (uIcc 0 v) :=
        continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
          (fun t ht=>Or.inl (by have H := (uIcc_of_le hv₀.le ▸ ht).1; change 1+t ≠ 0; linarith)))
      have HH := intervalIntegral.integral_mono_on hv₀.le (hInt g v hv₀.le) Hc.intervalIntegrable
        (fun t ht=>(div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _)).mp
          (hOrd t v ht.1 ht.2))
      rw [intervalIntegral.integral_const_mul] at HH
      exact HH.trans (mul_le_mul_of_nonneg_left (pratt_label_moment_integral_power d v hd hv₀.le) hSV)
    have hNum : a/v*(S v*((1+v)^(d+1)/(d+1)))≤
        (a*(1+1/U₀)/(1+d))*S v*(1+v)^d := by
      rw [Real.rpow_add (by linarith : 0<1+v),Real.rpow_one]
      have HE : a/v*(S v*((1+v)^d*(1+v)/(d+1)))=
          ((a/(1+d))*(1+1/v))*S v*(1+v)^d := by field_simp [hv₀.ne']; ring
      rw [HE]
      have HB := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hU₀ hv
      have H₁ := mul_le_mul_of_nonneg_left (add_le_add_left HB (1:ℝ)) (by positivity : 0≤a/(1+d))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (H₁.trans_eq (by ring)) hSV) hVp.le
    apply (div_le_iff₀ hVp).mpr
    refine (hRec g v hv).trans ?_
    refine (add_le_add (add_le_add_right ((mul_le_mul_of_nonneg_left HInt (by positivity)).trans hNum) _)
      le_rfl).trans_eq ?_
    unfold ρ
    ring
  have HS : S u≤K := by
    apply csSup_le (hN u hu)
    rintro y ⟨t,ht,rfl⟩
    by_cases hTU : U₀≤t
    · by_cases hk : S u≤K
      · have HT := (hLarge t hTU).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left ((hMono t u ht.1 ht.2).trans hk) hρ₀) _)
        have HB : b≤(1-ρ)*K := by
          exact ((div_le_iff₀ (by linarith : 0<1-ρ)).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
        linarith only [HT,HB]
      · exfalso
        have hKU : K<S u := lt_of_not_ge hk
        have hKB : b/(1-ρ)<S u := (le_max_right _ _).trans_lt hKU
        have HH : ρ*S u+b<S u := by
          have H := (div_lt_iff₀ (by linarith : 0<1-ρ)).mp hKB
          linarith only [H]
        have HJ : S u≤max K (ρ*S u+b) := by
          apply csSup_le (hN u hu)
          rintro y ⟨v,hv,rfl⟩
          by_cases hVU : U₀≤v
          · exact ((hLarge v hVU).trans (add_le_add_right
              (mul_le_mul_of_nonneg_left (hMono v u hv.1 hv.2) hρ₀) _)).trans (le_max_right _ _)
          · have HV : f v≤M := (div_le_self (hPos g v hv.1) (hW₁ v hv.1)).trans
              ((hBase g v hv.1).trans (mul_le_mul_of_nonneg_left (by linarith only [le_of_not_ge hVU]) hD))
            exact HV.trans ((le_max_left _ _).trans (le_max_left _ _))
        exact (not_lt_of_ge HJ) (max_lt hKU HH)
    · have HT : f t≤M := (div_le_self (hPos g t ht.1) (hW₁ t ht.1)).trans
        ((hBase g t ht.1).trans (mul_le_mul_of_nonneg_left (by linarith only [le_of_not_ge hTU]) hD))
      exact HT.trans (le_max_left _ _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp ((hOrd u u hu le_rfl).trans HS)

#print axioms pratt_label_moment_envelope_contract
end
end Pratt
