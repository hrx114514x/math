import Suite.FranklV22YZEarlyHingeContrast
import Suite.FranklV22YZEarlyCountSlope

namespace FranklV22YZEarlyHistoryTransport
open Real Set Filter FranklV22YZEarlyHingeContrast
open scoped Topology

noncomputable def Hn (y x : ℝ) := H y x/y
noncomputable def Hnd (y x : ℝ) := (1-y)*L x/(1-y*x)^2

theorem Hn_deriv {y x : ℝ} (hy : y∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (Hn y) (Hnd y x) x := by
  convert (H_deriv hy hx).div_const y using 1
  unfold Hnd
  have X : 1-y*x≠0 := by nlinarith [mul_pos hy.1 (sub_pos.mpr hx.2),hy.2]
  field_simp [hy.1.ne',X,mul_ne_zero (pow_ne_zero 2 X) hy.1.ne',
    mul_ne_zero hy.1.ne' (pow_ne_zero 2 X)]
  <;> ring

theorem Hn_pos {y x : ℝ} (hy : y∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    0<Hn y x := div_pos (H_pos hy hx) hy.1

theorem Hnd_pos {y x : ℝ} (hy : y∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    0<Hnd y x := by
  unfold Hnd
  exact div_pos (mul_pos (sub_pos.mpr hy.2) (L_pos hx))
    (pow_pos (by nlinarith [mul_pos hy.1 (sub_pos.mpr hx.2),hy.2]) _)

theorem Hn_zero (y : ℝ) : Hn y 0=0 := by simp [Hn,H,L]
theorem Hn_one (y : ℝ) : Hn y 1=L y/y := by simp [Hn,H]

theorem Hn_cont {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) :
    ContinuousOn (Hn y) (Icc (0:ℝ) 1) := by
  intro x hx
  have hQ : 0<1-y*x := by nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hx.2),hy.2]
  have C : ContinuousAt (fun z : ℝ => 1-y*z) x := continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have A : ContinuousAt (fun z : ℝ => negMulLog (1-z)) x :=
    Real.continuous_negMulLog.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have B : ContinuousAt (fun z : ℝ => (-log (1-y*z)-y*negMulLog (1-z)/(1-y*z))/y) x :=
    (((C.log hQ.ne').neg).sub ((continuousAt_const.mul A).div C hQ.ne')).div_const y
  have E : Hn y = (fun z : ℝ => (-log (1-y*z)-y*negMulLog (1-z)/(1-y*z))/y) := by
    funext z
    unfold Hn H L negMulLog
    ring
  rw [E]
  exact B.continuousWithinAt

theorem Hnd_ratio (y q x : ℝ) (hy : y∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) :
    Hnd y x/Hnd q x = ((1-y)/(1-q))*((1-q*x)/(1-y*x))^2 := by
  have X : 1-y*x≠0 := by nlinarith [mul_pos hy.1 (sub_pos.mpr hx.2),hy.2]
  have Y : 1-q*x≠0 := by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]
  have N : (1-q)*L x≠0 := (mul_pos (sub_pos.mpr hq.2) (L_pos hx)).ne'
  unfold Hnd
  field_simp [X,Y,N,(L_pos hx).ne',(sub_pos.mpr hq.2).ne']
  <;> ring

theorem Hn_ratio_antitone (y q : ℝ) (hy : y∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (hyq : y≤q) : AntitoneOn (fun x=>Hn y x/Hn q x) (Ioo (0:ℝ) 1) := by
  apply FranklV22YZEarlyCountSlope.ratio_antitone_from_deriv_ratio _ _ _ _
    (Hn_zero y) (Hn_zero q) (Hn_cont hy |>.mono (fun x hx=>⟨hx.1,hx.2.le⟩))
    (Hn_cont hq |>.mono (fun x hx=>⟨hx.1,hx.2.le⟩))
    (fun _ hx=>Hn_deriv hy hx) (fun _ hx=>Hn_deriv hq hx) (fun _ hx=>Hnd_pos hq hx)
  intro x X z Z XZ
  dsimp only
  rw [Hnd_ratio y q z hy hq Z,Hnd_ratio y q x hy hq X]
  have hX : 0<1-y*x := by nlinarith [mul_pos hy.1 (sub_pos.mpr X.2),hy.2]
  have hZ : 0<1-y*z := by nlinarith [mul_pos hy.1 (sub_pos.mpr Z.2),hy.2]
  have hZq : 0<1-q*z := by nlinarith [mul_pos hq.1 (sub_pos.mpr Z.2),hq.2]
  have E : (1-q*z)/(1-y*z)≤(1-q*x)/(1-y*x) := by
    apply (div_le_div_iff₀ hZ hX).2
    nlinarith [mul_nonneg (sub_nonneg.mpr XZ) (sub_nonneg.mpr hyq)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hZq.le hZ.le) E 2)
    (div_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hq.2.le))

theorem Hn_ratio_bound (y q x : ℝ) (hy : y∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) :
    q*(1-y)/L q*Hn q x≤Hn y x := by
  rcases le_total y q with low|high
  · let S : Set ℝ := Ioo x 1
    have hc : (1:ℝ)∈closure S := by
      dsimp [S]; rw [closure_Ioo hx.2.ne]; exact ⟨hx.2.le,le_rfl⟩
    haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hc
    have C (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : ContinuousWithinAt (Hn a) S 1 :=
      ((Hn_cont ha) 1 ⟨by norm_num,le_rfl⟩).mono (fun z hz=>⟨hx.1.le.trans hz.1.le,hz.2.le⟩)
    have LC : ContinuousWithinAt (fun z => Hn y z/Hn q z) S 1 :=
      (C y hy).div (C q hq) (by rw [Hn_one]; exact (div_pos (L_pos hq) hq.1).ne')
    have E : Hn y 1/Hn q 1≤Hn y x/Hn q x := by
      apply le_of_tendsto (x := 𝓝[S] (1:ℝ)) LC
      filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
      exact Hn_ratio_antitone y q hy hq low hx ⟨hx.1.trans hz.1,hz.2⟩ hz.1.le
    have ly : y≤L y := by
      have a := Real.log_le_sub_one_of_pos (sub_pos.mpr hy.2)
      unfold L
      linarith
    have M : q*(1-y)/L q ≤ Hn y 1/Hn q 1 := by
      simp only [Hn_one]
      have Eq : (L y/y)/(L q/q)=(q/L q)*(L y/y) := by field_simp [hy.1.ne',hq.1.ne',(L_pos hq).ne'] <;> ring
      rw [Eq,show q*(1-y)/L q=q/L q*(1-y) by ring]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hq.1.le (L_pos hq).le)
      exact (show 1-y≤1 by linarith [hy.1]).trans ((le_div_iff₀ hy.1).2 (by simpa using ly))
    exact (le_div_iff₀ (Hn_pos hq hx)).1 (M.trans E)
  · let c := (1-y)/(1-q)
    have D (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : 0≤Hnd y z-c*Hnd q z := by
      have E := Hnd_ratio y q z hy hq hz
      have V : 1≤(1-q*z)/(1-y*z) := (le_div_iff₀ (by nlinarith [mul_pos hy.1 (sub_pos.mpr hz.2),hy.2])).2
        (by nlinarith [mul_nonneg (sub_nonneg.mpr high) hz.1.le])
      have G : c≤Hnd y z/Hnd q z := by
        rw [E]
        exact le_mul_of_one_le_right (div_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hq.2.le))
          (one_le_pow₀ V)
      exact sub_nonneg.mpr ((le_div_iff₀ (Hnd_pos hq hz)).1 G)
    have E : c*Hn q x≤Hn y x := by
      have M : MonotoneOn (fun z => Hn y z-c*Hn q z) (Ico (0:ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
        · exact ((Hn_cont hy).sub (continuousOn_const.mul (Hn_cont hq))).mono
            (fun z hz => ⟨hz.1,hz.2.le⟩)
        · rw [interior_Ico]
          exact fun z hz=>((Hn_deriv hy hz).sub ((Hn_deriv hq hz).const_mul c)).differentiableAt.differentiableWithinAt
        · rw [interior_Ico]
          intro z hz
          rw [((Hn_deriv hy hz).sub ((Hn_deriv hq hz).const_mul c)).deriv]
          exact D z hz
      have A := M (by norm_num : (0:ℝ)∈Ico 0 1) ⟨hx.1.le,hx.2⟩ hx.1.le
      simpa [Hn_zero,sub_nonneg] using A
    have lq : q≤L q := by
      have a := Real.log_le_sub_one_of_pos (sub_pos.mpr hq.2)
      unfold L
      linarith
    have M : q*(1-y)/L q≤c := by
      unfold c
      have Q : q*(1-q)≤L q := (mul_le_of_le_one_right hq.1.le (by linarith [hq.1])).trans lq
      apply (div_le_div_iff₀ (L_pos hq) (sub_pos.mpr hq.2)).2
      nlinarith [mul_le_mul_of_nonneg_right Q (sub_nonneg.mpr hy.2.le)]
    exact (mul_le_mul_of_nonneg_right M (Hn_pos hq hx).le).trans E

open FranklV22YZEarlyTangent (A0 A0_derivative)

noncomputable def VP (y q x : ℝ) :=
  A0 (y*x)-A0 (y*q) - (L (y*q)/(y*L q))*(A0 x-A0 q)
noncomputable def VP₁ (y q x : ℝ) :=
  L (y*x)/(y*L x)-L (y*q)/(y*L q)

private theorem mul_in {y x : ℝ} (hy : y∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    y*x∈Ioo (0:ℝ) 1 :=
  ⟨mul_pos hy.1 hx.1,by nlinarith [mul_pos hy.1 (sub_pos.mpr hx.2),hy.2]⟩

theorem VP_deriv (y q x : ℝ) (hy : y∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (VP y q) ((-L x/x^2)*VP₁ y q x) x := by
  have P := (A0_derivative (y*x) (mul_in hy hx)).comp x
    ((hasDerivAt_const x y).mul (hasDerivAt_id x))
  have R := (A0_derivative x hx).sub (hasDerivAt_const x (A0 q))
  have T := ((P.sub (hasDerivAt_const x (A0 (y*q)))).sub
    ((hasDerivAt_const x (L (y*q)/(y*L q))).mul R))
  convert T using 1
  simp only [VP₁,L,id_eq,zero_mul,mul_one,sub_zero,zero_add,zero_sub,neg_neg]
  have NQ : log (1-q)≠0 := (log_neg (sub_pos.mpr hq.2) (by linarith [hq.1])).ne
  have NX : log (1-x)≠0 := (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).ne
  field_simp [hy.1.ne',hx.1.ne',NX,NQ]
  <;> ring

theorem VP₁_deriv (y q x : ℝ) (hy : y∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (VP₁ y q) (-Hn y x/((1-x)*(L x)^2)) x := by
  have I := (L_deriv (mul_in hy hx).2).comp x
    ((hasDerivAt_const x y).mul (hasDerivAt_id x))
  have N := (hasDerivAt_const x y).mul (L_deriv hx.2)
  have J := I.div N (mul_pos hy.1 (L_pos hx)).ne'
  convert (J.sub (hasDerivAt_const x (L (y*q)/(y*L q)))) using 1
  simp [Hn,H]
  have X : 1-x≠0 := (sub_pos.mpr hx.2).ne'
  have Y : 1-y*x≠0 := (sub_pos.mpr (mul_in hy hx).2).ne'
  field_simp [X,Y,hy.1.ne',(L_pos hx).ne',mul_ne_zero Y X,
    mul_ne_zero X Y,mul_ne_zero hy.1.ne' X]
  <;> ring

theorem actual_history_pointwise_open (y q x : ℝ) (hy : y∈Ioo (0:ℝ) 1)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    (q*(1-y)/L q)*VP q q x≤VP y q x := by
  let c := q*(1-y)/L q
  let T : ℝ→ℝ := fun z => VP₁ y q z-c*VP₁ q q z
  let F : ℝ→ℝ := fun z => VP y q z-c*VP q q z
  have TD (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
      HasDerivAt T ((c*Hn q z-Hn y z)/((1-z)*(L z)^2)) z := by
    convert (VP₁_deriv y q z hy hz).sub ((VP₁_deriv q q z hq hz).const_mul c) using 1
    ring
  have FD (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : HasDerivAt F ((-L z/z^2)*T z) z := by
    convert (VP_deriv y q z hy hq hz).sub ((VP_deriv q q z hq hq hz).const_mul c) using 1
    unfold T
    ring
  have Tanti : AntitoneOn T (Ioo (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun z hz => (TD z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (TD z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z∈Ioo (0:ℝ) 1 := interior_subset hz
      rw [(TD z hz').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Hn_ratio_bound y q z hy hq hz'))
        (mul_nonneg (sub_nonneg.mpr hz'.2.le) (sq_nonneg _))
  have TZ : T q=0 := by simp [T,VP₁]
  have FZ : F q=0 := by simp [F,VP]
  have H : F q≤F x := by
    rcases le_total x q with E|E
    · have A : AntitoneOn F (Icc x q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun z hz => (FD z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hq.2⟩).continuousAt.continuousWithinAt
        · intro z hz
          have hz' : z∈Icc x q := interior_subset hz
          exact (FD z ⟨hx.1.trans_le hz'.1,hz'.2.trans_lt hq.2⟩).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : z∈Icc x q := interior_subset hz
          have a : z∈Ioo (0:ℝ) 1 := ⟨hx.1.trans_le hz'.1,hz'.2.trans_lt hq.2⟩
          rw [(FD z a).deriv]
          have P := Tanti a hq hz'.2
          rw [TZ] at P
          exact mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos a).le) (sq_nonneg _)) P
      exact A ⟨le_rfl,E⟩ ⟨E,le_rfl⟩ E
    · have A : MonotoneOn F (Icc q x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun z hz => (FD z ⟨hq.1.trans_le hz.1,hz.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
        · intro z hz
          have hz' : z∈Icc q x := interior_subset hz
          exact (FD z ⟨hq.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : z∈Icc q x := interior_subset hz
          have a : z∈Ioo (0:ℝ) 1 := ⟨hq.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩
          rw [(FD z a).deriv]
          have P := Tanti hq a hz'.1
          rw [TZ] at P
          exact mul_nonneg_of_nonpos_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos a).le) (sq_nonneg _)) P
      exact A ⟨le_rfl,E⟩ ⟨E,le_rfl⟩ E
  rw [FZ] at H
  exact sub_nonneg.mp H


private theorem A0_cont_at (x : ℝ) (nz : x≠0) : ContinuousAt A0 x := by
  unfold A0 FranklV10MaskedConstants.bitEntropy
  have G := FranklV10Coupling.entropyTerm_continuous
  exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div continuousAt_id nz

theorem actual_history_pointwise (y q x : ℝ) (hy : y∈Ioc (0:ℝ) 1)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioc (0:ℝ) 1) :
    (q*(1-y)/L q)*VP q q x≤VP y q x := by
  rcases eq_or_lt_of_le hy.2 with rfl|Y
  · have N := (L_pos hq).ne'
    simp [VP,div_self N]
  · rcases eq_or_lt_of_le hx.2 with rfl|X
    · let S : Set ℝ := Ioo 0 1
      have hc : (1:ℝ)∈closure S := by
        dsimp [S]; rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]; exact ⟨by norm_num,le_rfl⟩
      haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hc
      have CA (b : ℝ) (hp : b≠0) : ContinuousAt (VP b q) 1 := by
        have A : ContinuousAt (fun z : ℝ => b*z) 1 := continuousAt_const.mul continuousAt_id
        have H : ContinuousAt A0 ((fun z : ℝ => b*z) 1) := by simpa using A0_cont_at b hp
        unfold VP
        exact ((H.comp A).sub continuousAt_const).sub
          (continuousAt_const.mul ((A0_cont_at 1 one_ne_zero).sub continuousAt_const))
      have TL : ContinuousAt (fun z => (q*(1-y)/L q)*VP q q z) 1 :=
        continuousAt_const.mul (CA q hq.1.ne')
      apply le_of_tendsto_of_tendsto (b := 𝓝[S] (1:ℝ)) TL.continuousWithinAt
        (CA y hy.1.ne').continuousWithinAt
      filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
      exact actual_history_pointwise_open y q z ⟨hy.1,Y⟩ hq hz
    · exact actual_history_pointwise_open y q x ⟨hy.1,Y⟩ hq ⟨hx.1,X⟩

open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)

private theorem A0_mul (x : ℝ) : x*A0 x=bitEntropy x := by
  unfold A0
  by_cases h : x=0
  · simp [h,bitEntropy,FranklV10Coupling.entropyTerm]
  · field_simp

theorem actual_independent_history_gain {ι : Type*} [Fintype ι]
    (q m : ℝ) (w p : ι→ℝ) (hq : q∈Ioo (0:ℝ) 1) (hm : ∑ i,w i*p i=m)
    (hw : ∀ i,0≤w i) (hp : ∀ i,p i∈Icc 0 1)
    (hfit : ∑ i,w i*p i*A0 (p i)=m*A0 q) :
    (m+q/L q*(∑ i,w i*(p i*(1-p i)))) *
      ((∑ i,w i*p i*A0 (q*p i))-m*A0 (q*q))
       ≤ (∑ j,w j*(∑ i,w i*bitEntropy (p j*p i)))-(m/q)^2*bitEntropy (q*q) := by
  let ρ : ι→ℝ := fun i => w i*p i
  let D := (∑ i,ρ i*A0 (q*p i))-m*A0 (q*q)
  have rho0 (i : ι) : 0≤ρ i := mul_nonneg (hw i) (hp i).1
  have R (y : ℝ) :
      (∑ i,ρ i*VP y q (p i))=(∑ i,ρ i*A0 (y*p i))-m*A0 (y*q) := by
    have e (i : ι) :
        ρ i*VP y q (p i)=ρ i*A0 (y*p i)-A0 (y*q)*ρ i-
          (L (y*q)/(y*L q))*(ρ i*A0 (p i)-A0 q*ρ i) := by unfold VP; ring
    have F : (∑ i,(ρ i*A0 (p i)-A0 q*ρ i))=0 := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      dsimp [ρ]
      rw [hm,hfit]
      ring
    simp_rw [e,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [F,mul_zero,sub_zero]
    dsimp [ρ]
    rw [hm]
    ring
  have S (j : ι) :
      (q/L q)*(ρ j*(1-p j))*D ≤ ρ j*((∑ i,ρ i*A0 (p j*p i))-m*A0 (p j*q)) := by
    by_cases zj : p j=0
    · simp [ρ,zj]
    have Y : p j∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne (hp j).1 (Ne.symm zj),(hp j).2⟩
    have Hi (i : ι) :
        (q*(1-p j)/L q)*(ρ i*VP q q (p i))≤ρ i*VP (p j) q (p i) := by
      by_cases zi : p i=0
      · simp [ρ,zi]
      have X : p i∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne (hp i).1 (Ne.symm zi),(hp i).2⟩
      have e := mul_le_mul_of_nonneg_left (actual_history_pointwise (p j) q (p i) Y hq X) (rho0 i)
      simpa [mul_assoc,mul_left_comm,mul_comm] using e
    have E := Finset.sum_le_sum (s := Finset.univ) fun i _ => Hi i
    rw [← Finset.mul_sum,R,R] at E
    have G := mul_le_mul_of_nonneg_left E (rho0 j)
    dsimp only [D]
    convert G using 1
    ring
  have A := Finset.sum_le_sum (s := Finset.univ) fun j _ => S j
  have VA (j : ι) : q/L q*(ρ j*(1-p j))*D=
      (q/L q*D)*(w j*(p j*(1-p j))) := by dsimp [ρ]; ring
  have VB (j : ι) :
      ρ j*((∑ i,ρ i*A0 (p j*p i))-m*A0 (p j*q)) =
      w j*(∑ i,w i*bitEntropy (p j*p i))-m*(ρ j*A0 (q*p j)) := by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum]
    have HH (i : ι) : ρ j*(ρ i*A0 (p j*p i))=w j*(w i*bitEntropy (p j*p i)) := by
      calc
        _ = w j*(w i*((p j*p i)*A0 (p j*p i))) := by dsimp [ρ]; ring
        _ = _ := by rw [A0_mul]
    simp_rw [HH]
    rw [mul_comm (p j) q]
    ring
  simp_rw [VA,VB,Finset.sum_sub_distrib,← Finset.mul_sum] at A
  have HA : (m/q)^2*bitEntropy (q*q)=m^2*A0 (q*q) := by
    rw [← A0_mul (q*q)]
    field_simp [hq.1.ne']
    ring
  rw [HA]
  change (m+q/L q*(∑ i,w i*(p i*(1-p i))))*D ≤ _
  dsimp only [D,ρ] at A ⊢
  linear_combination A

end FranklV22YZEarlyHistoryTransport
#print axioms FranklV22YZEarlyHistoryTransport.actual_independent_history_gain
#print axioms FranklV22YZEarlyHistoryTransport.Hn_ratio_bound
