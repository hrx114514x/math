import Suite.FranklV22YZB39Barrier
import Suite.FranklV22YZB19CalibrationMean
namespace FranklV22YZB39ActualSlope
open Real Set
open FranklV22YZB39Barrier (F F_eq_count_slope actual_optimizer_in_barrier)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB19ActualCalibrationWindow (calibration_mono original_B19_calibration_window)
open FranklV22YZB19CalibrationMean (original_B19g_closed_mean_calibration)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt calibration_legal actual_calibrated_zero_count)

theorem calibrated_optimizer_close {m q p : ℝ} (M : m∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) :
    ∃ t∈Icc (edge p) (1-p), W (ellAt m q) p t=φ (ellAt m q) p ∧
      |calibration m q-t|≤p := by
  rcases P.2.eq_or_lt with E|R
  · subst p
    have H : edge (1:ℝ)=0 := by norm_num [edge]
    refine ⟨0,by norm_num [H],?_,?_⟩
    · simp [φ,H]
    · have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
      have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
      have V := calibration_legal M' Q'
      simpa only [sub_zero,abs_of_nonneg V.1.le] using V.2.le
  · have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
    have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
    let v0 := calibration m q
    have V : v0∈Ioo (0:ℝ) 1 := calibration_legal M' Q'
    have L : (0.61:ℝ)≤v0 :=
      (show (0.61:ℝ)≤calibration 0.6112 0.629 by norm_num [calibration]).trans
        (calibration_mono (by norm_num) (by norm_num) M.1 Q.1)
    have E : F 0 v0=ellAt m q := by
      have H := F_eq_count_slope (ell:=0) (by norm_num : (0:ℝ)∈Ico 0 1) V
      have E' : W 0 0=K0 0 := by funext t; simp [W]
      rw [E'] at H
      simpa only [ellAt,v0,sub_zero,one_mul] using H.symm
    obtain ⟨t,T,HT,T1,T2⟩ := actual_optimizer_in_barrier V L E
      (original_B19_calibration_window M Q).2.le ⟨P.1,R⟩
    have H0 := sub_pos.mpr R
    have Vt : t/(1-p)≤1 := (div_le_one H0).mpr T.2
    have N : 0≤t/(1-p) := V.1.le.trans T1
    have J : (1-p)*(t/(1-p))=t := by field_simp [H0.ne']
    refine ⟨t,T,HT,abs_le.mpr ⟨?_,?_⟩⟩
    · nlinarith only [T2,J,mul_nonneg P.1.le N]
    · nlinarith only [T1,J,mul_le_mul_of_nonneg_left Vt P.1.le]

theorem envelope_le_of_feasible {ell p t : ℝ} (T : t∈Icc (edge p) (1-p)) :
    φ ell p≤W ell p t := by
  unfold φ
  exact csInf_le ((isCompact_Icc.image (FranklV22YZB18CountMinimizer.continuous_W ell p)).bddBelow)
    ⟨t,T,rfl⟩

noncomputable def anchored (m q p : ℝ) := φ (ellAt m q) p - φ (ellAt m q) 0
noncomputable def G (m q p : ℝ) := anchored m q p/p

theorem anchored_increment_with_step_error {a b q p : ℝ}
    (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) (AB : a≤b) :
    |anchored b q p-anchored a q p|≤p*(ellAt b q-ellAt a q)+
       (1.8*(b-a))*(calibration b q-calibration a q) := by
  obtain ⟨ta,TA,EA,HA⟩ := calibrated_optimizer_close A Q P
  obtain ⟨tb,TB,EB,HB⟩ := calibrated_optimizer_close B Q P
  have AM : a∈Ioo (0:ℝ) 1 := ⟨by linarith [A.1],by linarith [A.2]⟩
  have BM : b∈Ioo (0:ℝ) 1 := ⟨by linarith [B.1],by linarith [B.2]⟩
  have QM : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  let za := calibration a q
  let zb := calibration b q
  have ZA := calibration_legal AM QM
  have ZB := calibration_legal BM QM
  have ca := (actual_calibrated_zero_count a q 0 AM QM (by norm_num)).1
  have cb := (actual_calibrated_zero_count b q 0 BM QM (by norm_num)).1
  have Z0 : edge (0:ℝ)=0 := by norm_num [edge]
  have zA : za∈Icc (edge (0:ℝ)) (1-0) := by rw [Z0,sub_zero]; exact ⟨ZA.1.le,ZA.2.le⟩
  have zB : zb∈Icc (edge (0:ℝ)) (1-0) := by rw [Z0,sub_zero]; exact ⟨ZB.1.le,ZB.2.le⟩
  let δ := ellAt b q-ellAt a q
  have D := original_B19g_closed_mean_calibration A B Q AB
  have D0 : 0≤δ := D.1
  have ZM : 0≤zb-za := sub_nonneg.mpr (calibration_mono AM.1 QM.1 AB le_rfl)
  have H (p t : ℝ) : W (ellAt b q) p t-W (ellAt a q) p t=-δ*t := by unfold W δ; ring
  have Pa := envelope_le_of_feasible (ell:=ellAt b q) TA
  have Pb := envelope_le_of_feasible (ell:=ellAt a q) TB
  have Pza := envelope_le_of_feasible (ell:=ellAt b q) zA
  have Pzb := envelope_le_of_feasible (ell:=ellAt a q) zB
  change W (ellAt a q) 0 za=φ (ellAt a q) 0 at ca
  change W (ellAt b q) 0 zb=φ (ellAt b q) 0 at cb
  have R := mul_le_mul_of_nonneg_right D.2 ZM
  change δ*(zb-za)≤_ at R
  have H1 := mul_le_mul_of_nonneg_left (abs_le.mp HA).2 D0
  have H2 := mul_le_mul_of_nonneg_left (abs_le.mp HB).1 D0
  change |anchored b q p-anchored a q p|≤p*δ+(1.8*(b-a))*(zb-za)
  change δ*(za-ta)≤δ*p at H1
  change δ*(-p)≤δ*(zb-tb) at H2
  have I1 : -δ*tb≤φ (ellAt b q) p-φ (ellAt a q) p := by linarith only [H p tb,Pb,EB]
  have I2 : φ (ellAt b q) p-φ (ellAt a q) p≤ -δ*ta := by linarith only [H p ta,Pa,EA]
  have I3 : -δ*zb≤φ (ellAt b q) 0-φ (ellAt a q) 0 := by linarith only [H 0 zb,Pzb,cb]
  have I4 : φ (ellAt b q) 0-φ (ellAt a q) 0≤ -δ*za := by linarith only [H 0 za,Pza,ca]
  have LL : -(p*δ+δ*(zb-za))≤(-δ*tb)-(-δ*za) := by linear_combination H2
  have HH : (-δ*ta)-(-δ*zb)≤p*δ+δ*(zb-za) := by linear_combination H1
  have RR := add_le_add_left R (p*δ)
  unfold anchored
  apply abs_le.mpr
  constructor
  · refine (neg_le_neg RR).trans (LL.trans ?_)
    linear_combination (sub_le_sub I1 I4)
  · refine le_trans ?_ (HH.trans RR)
    linear_combination (sub_le_sub I2 I3)


theorem anchored_refined {q p : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) (n : ℕ) :
    ∀ {a b : ℝ}, a∈Icc (0.6112:ℝ) 0.640 → b∈Icc (0.6112:ℝ) 0.640 → a≤b →
      |anchored b q p-anchored a q p|≤p*(ellAt b q-ellAt a q)+
       (1.8*(b-a)/(n+1:ℝ))*(calibration b q-calibration a q) := by
  induction n with
  | zero =>
    intro a b A B AB
    simpa only [Nat.cast_zero,zero_add,div_one] using anchored_increment_with_step_error A B Q P AB
  | succ n ih =>
    intro a b A B AB
    let c := (a+b)/2
    have AC : a≤c := by dsimp [c]; linarith only [AB]
    have CB : c≤b := by dsimp [c]; linarith only [AB]
    have C : c∈Icc (0.6112:ℝ) 0.640 := ⟨A.1.trans AC,CB.trans B.2⟩
    have A' : 0<a := by linarith [A.1]
    have C' : 0<c := A'.trans_le AC
    have Q' : 0<q := by linarith [Q.1]
    have Z1 := sub_nonneg.mpr (calibration_mono A' Q' AC le_rfl)
    have Z2 := sub_nonneg.mpr (calibration_mono C' Q' CB le_rfl)
    have E1 : 1.8*(c-a)/(n+1:ℝ)≤1.8*(b-a)/(n.succ+1:ℝ) := by
      have N : 0≤(n:ℝ) := Nat.cast_nonneg n
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [Nat.cast_succ]
      dsimp [c]
      nlinarith only [mul_nonneg (sub_nonneg.mpr AB) N]
    have E2 : 1.8*(b-c)/(n+1:ℝ)≤1.8*(b-a)/(n.succ+1:ℝ) := by
      convert E1 using 1
      dsimp [c]
      ring
    have L := ih A C AC
    have R := ih C B CB
    have T := abs_add_le (anchored b q p-anchored c q p) (anchored c q p-anchored a q p)
    rw [show anchored b q p-anchored c q p+(anchored c q p-anchored a q p)=
      anchored b q p-anchored a q p by ring] at T
    linarith only [L,R,T,mul_le_mul_of_nonneg_right E1 Z1,mul_le_mul_of_nonneg_right E2 Z2]

theorem anchored_Lipschitz_in_actual_calibration {a b q p : ℝ}
    (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) (AB : a≤b) :
    |anchored b q p-anchored a q p|≤p*(ellAt b q-ellAt a q) := by
  refine le_of_forall_pos_le_add fun ε E=>?_
  let K := 1.8*(b-a)*(calibration b q-calibration a q)
  have K0 : 0≤K := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr AB))
    (sub_nonneg.mpr (calibration_mono (by linarith [A.1]) (by linarith [Q.1]) AB le_rfl))
  have K1 : 0<K+1 := by linarith only [K0]
  obtain ⟨n,N⟩ := exists_nat_one_div_lt (div_pos E K1)
  have H := (div_lt_div_iff₀ (show (0:ℝ)<(n:ℝ)+1 by positivity) K1).mp N
  have L : K/((n:ℝ)+1)≤ε := (div_le_iff₀ (by positivity)).mpr (by linarith only [H])
  have R := anchored_refined Q P n A B AB
  have U : 1.8*(b-a)/(n+1:ℝ)*(calibration b q-calibration a q)=K/(n+1:ℝ) := by
    dsimp [K]
    ring
  exact R.trans (add_le_add_left (U.trans_le L) _)

theorem original_B39_actual_anchored_count_bound {a b q p : ℝ}
    (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) (AB : a≤b) :
    |G b q p-G a q p|≤ellAt b q-ellAt a q ∧
      |G b q p-G a q p|≤1.8*(b-a) := by
  have H := anchored_Lipschitz_in_actual_calibration A B Q P AB
  have L : |G b q p-G a q p|≤ellAt b q-ellAt a q := by
    unfold G
    rw [←sub_div,abs_div,abs_of_pos P.1]
    exact (div_le_iff₀ P.1).mpr (by simpa only [mul_comm] using H)
  exact ⟨L,L.trans (original_B19g_closed_mean_calibration A B Q AB).2⟩


end FranklV22YZB39ActualSlope
#print axioms FranklV22YZB39ActualSlope.calibrated_optimizer_close
#print axioms FranklV22YZB39ActualSlope.anchored_increment_with_step_error

#print axioms FranklV22YZB39ActualSlope.original_B39_actual_anchored_count_bound
