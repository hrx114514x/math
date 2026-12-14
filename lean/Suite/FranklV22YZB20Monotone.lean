import Suite.FranklV22YZB20ExactContact
namespace FranklV22YZB20Monotone
open Real Set
open FranklV22YZB20ActualCommon
open FranklV22YZB20UpperCrossing
open FranklV22YZB20ExactContact (contact_le_actual_cutoff)
open FranklV22YZB20CommonHinge (Crossing commonPrice)
open FranklV22YZB18LiteralIdentity (dh)
open FranklV22YZLateS30RawAccount (originalK)
open FranklV22ShiftKernelJensen (kfun)
open FranklV22ShiftKernelGlue (minorant)
open FranklV22ShiftActualMinorant (K_concave)
open FranklV22YZEarlyTangent (A0)

theorem cutoff_antitone {k t u : ℝ} (H : t^2≤u^2)
    (C : Crossing k u (upperCrossing k u)) :
    upperCrossing k u≤upperCrossing k t :=
  contact_le_actual_cutoff ⟨C.pos.le,C.upper.le⟩ (by rw [C.value]; exact H)

theorem past_cutoff {k t x : ℝ} (X : x∈Icc (0:ℝ) 1)
    (A : upperCrossing k t < x) : kfun k (x*x)<t^2 := by
  by_contra! H
  exact not_le_of_gt A (contact_le_actual_cutoff X H)

theorem between_cutoffs {k t u d e x : ℝ} (C : Crossing k t d) (D : Crossing k u e)
    (H : u^2≤t^2) (L : d≤x) (R : x≤e) :
    u^2≤kfun k (x*x) := by
  have G := (K_concave k).convex_ge (u^2)
  rw [convex_iff_ordConnected] at G
  have DD : d*d∈{ y ∈ Icc (0:ℝ) 1 | u^2≤kfun k y } :=
    ⟨⟨mul_nonneg C.pos.le C.pos.le, mul_le_one₀ C.upper.le C.pos.le C.upper.le⟩,
     C.value ▸ H⟩
  have EE : e*e∈{ y ∈ Icc (0:ℝ) 1 | u^2≤kfun k y } :=
    ⟨⟨mul_nonneg D.pos.le D.pos.le, mul_le_one₀ D.upper.le D.pos.le D.upper.le⟩,
     D.value.ge⟩
  exact (G.out DD EE ⟨mul_self_le_mul_self C.pos.le L,
    mul_self_le_mul_self (C.pos.le.trans L) R⟩).2

theorem common_upper_formula {k t u δ x : ℝ}
    (T : 0≤t) (U : 0≤u) (DU : u^2=t^2-δ*0.09) (Δ : 0≤δ)
    (C : Crossing k t (upperCrossing k t))
    (D : Crossing k u (upperCrossing k u))
    (X : x∈Icc (0:ℝ) 1) (X18 : 0.18≤x)
    (HD : upperCrossing k t < x) :
    commonPrice k t u (upperCrossing k t) (upperCrossing k u) δ x =
      kfun k (x*x)+t^2 := by
  have UT : u^2≤t^2 := by nlinarith only [DU,Δ]
  have UT' : u≤t := (sq_le_sq₀ U T).mp UT
  unfold commonPrice minorant
  rw [if_neg (not_le_of_gt HD)]
  apply min_eq_left
  by_cases E : x≤upperCrossing k u
  · rw [if_pos E]
    have L := between_cutoffs C D UT HD.le E
    have R := past_cutoff X HD
    let y := √(kfun k (x*x))
    have Y0 : 0≤y := sqrt_nonneg _
    have Y2 : y^2=kfun k (x*x) := sq_sqrt ((sq_nonneg u).trans L)
    have YL : u≤y := by nlinarith only [Y0,U,Y2,L]
    have YR : y≤t := by nlinarith only [Y0,T,Y2,R]
    have S1 : (y-u)^2≤(t-u)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr YR) (add_nonneg (sub_nonneg.mpr YL) (sub_nonneg.mpr UT'))]
    have S2 : (t-u)^2≤δ*0.09 := by
      nlinarith only [DU,mul_nonneg U (sub_nonneg.mpr UT')]
    have Pay := mul_le_mul_of_nonneg_left X18 Δ
    change kfun k (x*x)+t^2≤2*u*y-u^2+u^2+δ*x
    nlinarith only [Y2,DU,S1,S2,Pay]
  · rw [if_neg E]
    have Pay := mul_le_mul_of_nonneg_left X18 Δ
    nlinarith only [DU,Pay,Δ]


theorem common_lower_formula {k t u δ x : ℝ}
    (A : x≤upperCrossing k t) (B : x≤upperCrossing k u) :
    commonPrice k t u (upperCrossing k t) (upperCrossing k u) δ x =
      2*t*√(kfun k (x*x))+min 0 (δ*x-2*(t-u)*√(kfun k (x*x))) := by
  unfold commonPrice minorant
  rw [if_pos A,if_pos B,add_min]
  congr 1 <;> ring

theorem root_gap_antitone {a b c d δ : ℝ}
    (A : 0<a) (C : 0<c) (AC : a≤c) (B : 0<b) (D : 0<d)
    (R : b^2=a^2-δ) (S : d^2=c^2-δ) (H : 0≤δ) :
    c-d≤a-b := by
  have U : b≤d := (sq_le_sq₀ B.le D.le).mp (by rw [R,S]; linarith only [(sq_le_sq₀ A.le C.le).mpr AC])
  have G : 0≤c-d := sub_nonneg.mpr ((sq_le_sq₀ D.le C.le).mp (by linarith only [S,H]))
  apply le_of_mul_le_mul_right _ (add_pos A B)
  calc
    (c-d)*(a+b) ≤ (c-d)*(c+d) := mul_le_mul_of_nonneg_left (add_le_add AC U) G
    _ = (a-b)*(a+b) := by nlinarith only [R,S]

theorem correction_mono {a b x r y v w : ℝ}
    (A : 0<a) (B : a≤b) (X : 0<x) (VW : v≤w) (W : w≤0) :
    (2*(a*r)*y+v)/(a*x) ≤ (2*(b*r)*y+w)/(b*x) := by
  apply (div_le_div_iff₀ (mul_pos A X) (mul_pos (A.trans_le B) X)).mpr
  have L : v*(b*x) ≤ w*(a*x) := calc
    v*(b*x) ≤ w*(b*x) := mul_le_mul_of_nonneg_right VW (mul_nonneg (A.trans_le B).le X.le)
    _ ≤ w*(a*x) := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right B X.le) W
  linear_combination L

theorem upper_mean_mono {a b x r F : ℝ}
    (A : 0<a) (B : a≤b) (X : 0<x) (K : F≤(a*r)^2) :
    (F+(a*r)^2)/(a*x) ≤ (F+(b*r)^2)/(b*x) := by
  apply (div_le_div_iff₀ (mul_pos A X) (mul_pos (A.trans_le B) X)).mpr
  have R : (a*r)^2≤a*b*r^2 := by
    have P := mul_nonneg (mul_nonneg A.le (sub_nonneg.mpr B)) (sq_nonneg r)
    nlinarith only [P]
  have L := mul_nonneg (mul_nonneg (sub_nonneg.mpr B) X.le)
    (sub_nonneg.mpr (K.trans R))
  linear_combination L

theorem crossing_mean_mono {a b x r F v : ℝ}
    (A : 0<a) (B : a≤b) (X : 0<x) (F0 : 0≤F) (V : v≤0) :
    (2*(a*r)*√F+v)/(a*x) ≤ (F+(b*r)^2)/(b*x) := by
  apply (div_le_div_iff₀ (mul_pos A X) (mul_pos (A.trans_le B) X)).mpr
  have L := mul_nonneg (sq_nonneg (b*r-√F)) (mul_nonneg A.le X.le)
  have R := mul_nonpos_of_nonpos_of_nonneg V (mul_nonneg (A.trans_le B).le X.le)
  have E := congrArg (fun t : ℝ => (a*x)*t) (sq_sqrt F0)
  dsimp only at E
  have R' := neg_nonneg.mpr R
  linear_combination L + R' + E


theorem original_B20_normalized_common_monotone {a b q x : ℝ}
    (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (AB : a≤b) (BQ : b≤q)
    (X : x∈Ioc (0:ℝ) 1) :
    commonKernel a q x/(a*x)≤commonKernel b q x/(b*x) := by
  have AQ := AB.trans BQ
  obtain ⟨AP,AM,AE,AH,AC⟩ := actual_common_root_parameters A Q AQ
  obtain ⟨BP,BM,BE,BH,BC⟩ := actual_common_root_parameters B Q BQ
  have d0 := original_hinge_price_range.1.le
  have A0' : 0<a := by linarith [A.1]
  have Q01 : q∈Icc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have QQ : q^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg q,pow_le_one₀ Q01.1 Q01.2⟩
  have CAp := actual_upper_crossing original_common_k_range.1 AP QQ AC
  have CAm := actual_upper_crossing original_common_k_range.1 AM QQ (AH.le.trans AC)
  have CBp := actual_upper_crossing original_common_k_range.1 BP QQ BC
  have CBm := actual_upper_crossing original_common_k_range.1 BM QQ (BH.le.trans BC)
  have Hqa : q≤upperCrossing originalK (tplus a q) :=
    contact_le_actual_cutoff Q01 (by simpa only [pow_two] using AC)
  have Hqb : q≤upperCrossing originalK (tplus b q) :=
    contact_le_actual_cutoff Q01 (by simpa only [pow_two] using BC)
  have CA := cutoff_antitone AH.le CAp
  have CB := cutoff_antitone BH.le CBp
  let r := √(A0 (q^2)-originalK)
  have PA : tplus a q=a*r := rfl
  have PB : tplus b q=b*r := rfl
  have M : tplus a q≤tplus b q := by rw [PA,PB]; exact mul_le_mul_of_nonneg_right AB (sqrt_nonneg _)
  have DD := cutoff_antitone ((sq_le_sq₀ AP.le BP.le).mpr M) CBp
  have Gap : tplus b q-tminus b q≤tplus a q-tminus a q :=
    root_gap_antitone AP BP M AM BM AE BE (mul_nonneg d0 (by norm_num))
  let F := kfun originalK (x*x)
  have XX : x∈Icc (0:ℝ) 1 := ⟨X.1.le,X.2⟩
  have UL {m : ℝ} {p : ℝ} (H : 0.629≤p) (R : p≤upperCrossing originalK (tplus m q))
      (C : upperCrossing originalK (tplus m q)<x) : 0.18≤x := by
    linarith only [H,R,C]
  unfold commonKernel
  by_cases HB : x≤upperCrossing originalK (tplus b q)
  · have HA := HB.trans DD
    rw [common_lower_formula HA (HA.trans CA),common_lower_formula HB (HB.trans CB)]
    have G : dh*x-2*(tplus a q-tminus a q)*√F≤dh*x-2*(tplus b q-tminus b q)*√F := by
      nlinarith only [mul_le_mul_of_nonneg_right Gap (sqrt_nonneg F)]
    rw [PA,PB]
    exact correction_mono A0' AB X.1 (min_le_min le_rfl G) (min_le_left _ _)
  · have HB' := lt_of_not_ge HB
    rw [common_upper_formula BP.le BM.le BE d0 CBp CBm XX (UL Q.1 Hqb HB') HB']
    by_cases HA : x≤upperCrossing originalK (tplus a q)
    · rw [common_lower_formula HA (HA.trans CA)]
      have DF : 0≤F := by
        have H : upperCrossing originalK (tplus a q)*upperCrossing originalK (tplus a q)≤1 := mul_le_one₀ CAp.upper.le CAp.pos.le CAp.upper.le
        apply FranklV22ShiftActualMinorant.K_nonneg_before (mul_pos CAp.pos CAp.pos) H
          (mul_nonneg X.1.le X.1.le) (mul_self_le_mul_self X.1.le HA)
        rw [CAp.value]
        exact sq_nonneg _
      rw [PA,PB]
      exact crossing_mean_mono A0' AB X.1 DF (min_le_left _ _)
    · have HA' := lt_of_not_ge HA
      rw [common_upper_formula AP.le AM.le AE d0 CAp CAm XX (UL Q.1 Hqa HA') HA']
      have FF := (past_cutoff XX HA').le
      rw [PA] at FF
      rw [PA,PB]
      exact upper_mean_mono A0' AB X.1 FF


/-- The actual B.41 common correction for an unchanged positive size-biased arm. -/
theorem original_B41_same_arm_common_correction {I : Type*} [Fintype I]
    (p x : I→ℝ) (P : ∀ i,0≤p i) (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    {a b q : ℝ} (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (AB : a≤b) (BQ : b≤q) :
    (∑ i,p i*(commonKernel a q (x i)/(a*x i)))-commonKernel a q q/(a*q) ≤
      (∑ i,p i*(commonKernel b q (x i)/(b*x i)))-commonKernel b q q/(b*q) := by
  rw [FranklV22YZB20ExactContact.actual_B20_contact_at_fit A Q (AB.trans BQ),
      FranklV22YZB20ExactContact.actual_B20_contact_at_fit B Q BQ]
  apply sub_le_sub_right
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (original_B20_normalized_common_monotone A B Q AB BQ (X i)) (P i)

end FranklV22YZB20Monotone
#print axioms FranklV22YZB20Monotone.common_upper_formula

#print axioms FranklV22YZB20Monotone.original_B20_normalized_common_monotone
#print axioms FranklV22YZB20Monotone.original_B41_same_arm_common_correction
