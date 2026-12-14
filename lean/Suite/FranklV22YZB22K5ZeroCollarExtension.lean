import Suite.FranklV22YZB22K5ActualZeroCollar
namespace FranklV22YZB22K5ZeroCollarExtension
open Real Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5LowerTrial (F FE literal_trial_margin true_zero_cancellation original_K5_lower_trial_positive)
open FranklV22YZB22K5ZeroCollar (check check_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB21K3Mean (val)
open FranklV22YZIntervals (QInterval Holds)

abbrev Qbox := FranklV22YZB22K5ActualZeroCollar.Qbox
def Padd : QInterval := ⟨0.01,0.02⟩
set_option maxRecDepth 14500 in
set_option maxHeartbeats 0 in
theorem added_derivative_cert : check 11 Padd Qbox=true := by native_decide

theorem positive_derivative_through_two_hundredths {x q : ℝ}
    (X : x∈Icc (0:ℝ) 0.02) (Q : q∈Icc (0.700:ℝ) 0.800) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt (fun u=>val u q FE) d x := by
  have HQ : Holds Qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  by_cases A : x≤0.01
  · have HX : Holds FranklV22YZB22K5ActualZeroCollar.Pbox x := by
      constructor
      · change ((0:ℚ):ℝ)≤x
        exact_mod_cast X.1
      · exact_mod_cast A
    exact check_sound 11 _ _ FranklV22YZB22K5ActualZeroCollar.original_zero_collar_cert HX HQ
  · have HX : Holds Padd x := by
      constructor
      · exact_mod_cast (lt_of_not_ge A).le
      · exact_mod_cast X.2
    exact check_sound 11 _ _ added_derivative_cert HX HQ

theorem original_K5_full_fit_collar_02 {p q : ℝ}
    (P : p∈Ioc (0:ℝ) 0.02) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  let f := fun u=>val u q FE
  have D (u : ℝ) (U : u∈Icc 0 p) :=
    positive_derivative_through_two_hundredths ⟨U.1,U.2.trans P.2⟩ Q
  obtain ⟨u,U,E⟩ := exists_deriv_eq_slope f P.1
    (fun u U=>(D u U).choose_spec.2.continuousAt.continuousWithinAt)
    (fun u U=>(D u ⟨U.1.le,U.2.le⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d,DP,DE⟩ := D u ⟨U.1.le,U.2.le⟩
  change HasDerivAt f d u at DE
  rw [DE.deriv] at E
  have J := (eq_div_iff (sub_pos.mpr P.1).ne').mp E
  have P1 : p<1 := P.2.trans_lt (by norm_num)
  change d*(p-0)=val p q FE-val 0 q FE at J
  rw [literal_trial_margin Q P1,literal_trial_margin Q (by norm_num : (0:ℝ)<1),
    true_zero_cancellation Q,sub_zero,sub_zero] at J
  refine ⟨original_K5_lower_trial_positive Q ⟨P.1,P1⟩ (J ▸ mul_pos DP P.1),?_⟩
  have q0 : 0≤q := (by norm_num : (0:ℝ)≤0.700).trans Q.1
  have B : (0.700:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) q0).mpr Q.1
  linarith only [B,P.2]

end FranklV22YZB22K5ZeroCollarExtension
#print axioms FranklV22YZB22K5ZeroCollarExtension.added_derivative_cert
#print axioms FranklV22YZB22K5ZeroCollarExtension.original_K5_full_fit_collar_02
