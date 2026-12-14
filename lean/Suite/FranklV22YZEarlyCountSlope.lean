import Suite.FranklV22YZEarlyCountCurvature

namespace FranklV22YZEarlyCountSlope
open Real Set
theorem ratio_antitone_from_deriv_ratio
    (f g df dg : ℝ→ℝ) (F0 : f 0=0) (G0 : g 0=0)
    (FC : ContinuousOn f (Ico (0:ℝ) 1)) (GC : ContinuousOn g (Ico (0:ℝ) 1))
    (FD : ∀ x∈Ioo (0:ℝ) 1,HasDerivAt f (df x) x)
    (GD : ∀ x∈Ioo (0:ℝ) 1,HasDerivAt g (dg x) x)
    (GDpos : ∀ x∈Ioo (0:ℝ) 1,0<dg x)
    (rat : AntitoneOn (fun x=>df x/dg x) (Ioo (0:ℝ) 1)) :
    AntitoneOn (fun x=>f x/g x) (Ioo (0:ℝ) 1) := by
  have inc : StrictMonoOn g (Ico (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) GC
    rw [interior_Ico]
    intro x hx
    rw [(GD x hx).deriv]
    exact GDpos x hx
  intro x X y Y XY
  rcases eq_or_lt_of_le XY with rfl | xy
  · exact le_rfl
  have xg : 0<g x := by
    have H := inc (by norm_num : (0:ℝ)∈Ico 0 1) ⟨X.1.le,X.2⟩ X.1
    simpa [G0] using H
  have gg : g x<g y := inc ⟨X.1.le,X.2⟩ ⟨Y.1.le,Y.2⟩ xy
  have yg : 0<g y := xg.trans gg
  have C (a b : ℝ) (ha : 0≤a) (hb : b<1) (ab : a<b) :
      ∃ c∈Ioo a b, df c/dg c=(f b-f a)/(g b-g a) := by
    obtain ⟨c,hc,E⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f df ab
      (FC.mono (fun z hz => ⟨ha.trans hz.1,hz.2.trans_lt hb⟩))
      (fun z hz=>FD z ⟨ha.trans_lt hz.1,hz.2.trans hb⟩) g dg
      (GC.mono (fun z hz => ⟨ha.trans hz.1,hz.2.trans_lt hb⟩))
      (fun z hz=>GD z ⟨ha.trans_lt hz.1,hz.2.trans hb⟩)
    have hpos := GDpos c ⟨ha.trans_lt hc.1,hc.2.trans hb⟩
    have gpos : 0<g b-g a := sub_pos.mpr (inc ⟨ha,ab.trans hb⟩ ⟨ha.trans ab.le,hb⟩ ab)
    refine ⟨c,hc,?_⟩
    apply (div_eq_div_iff hpos.ne' gpos.ne').2
    linarith [E]
  obtain ⟨u,U,Ue⟩ := C 0 x (by norm_num) X.2 X.1
  obtain ⟨v,V,Ve⟩ := C x y X.1.le Y.2 xy
  have z := rat ⟨U.1,U.2.trans X.2⟩ ⟨X.1.trans V.1,V.2.trans Y.2⟩ (U.2.trans V.1).le
  dsimp only at z ⊢
  rw [Ue,Ve,F0,G0,sub_zero,sub_zero] at z
  have dz : (f y-f x)*g x≤f x*(g y-g x) := (div_le_div_iff₀ (sub_pos.mpr gg) xg).1 z
  apply (div_le_div_iff₀ yg xg).2
  linarith only [dz, show (f y-f x)*g x=f y*g x-f x*g x by ring,
    show f x*(g y-g x)=f x*g y-f x*g x by ring]

noncomputable def num (p b x : ℝ) :=
  FranklV22YZEarlyCountCurvature.KL p (p+b*x)
noncomputable def den (q x : ℝ) :=
  -log (1-x)+log (1-q*x)/q
noncomputable def numD (p b x : ℝ) := b^2*x/((p+b*x)*(1-p-b*x))
noncomputable def denD (q x : ℝ) := (1-q)*x/((1-x)*(1-q*x))

private theorem v01 (p b x : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hx : x∈Ioo (0:ℝ) 1) : p+b*x∈Ioo (0:ℝ) 1 :=
  ⟨by nlinarith [mul_pos hb hx.1],by nlinarith [mul_pos hb (sub_pos.mpr hx.2)]⟩

theorem num_deriv (p b x : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt (num p b) (numD p b x) x := by
  have V : HasDerivAt (fun z : ℝ => p+b*z) b x := by
    convert (hasDerivAt_const x p).add ((hasDerivAt_id x).const_mul b) using 1 <;> simp
  have P := v01 p b x hp hb hpb hx
  have V' := (hasDerivAt_const x (1:ℝ)).sub V
  have C := ((hasDerivAt_const x p).mul ((hasDerivAt_const x (log p)).sub (V.log P.1.ne'))).add
    ((hasDerivAt_const x (1-p)).mul ((hasDerivAt_const x (log (1-p))).sub
      (V'.log (sub_pos.mpr P.2).ne')))
  convert C using 1
  simp only [numD,zero_sub,zero_mul,zero_add]
  have pp : p+b*x≠0 := P.1.ne'
  have nn : 1-p-b*x≠0 := by linarith [P.2]
  rw [show 1-(p+b*x)=1-p-b*x by ring]
  field_simp [pp,nn,mul_ne_zero pp nn]
  <;> ring

theorem den_deriv (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (den q) (denD q x) x := by
  have QX : 0<1-q*x := by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]
  have XX : 0<1-x := sub_pos.mpr hx.2
  have A := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log XX.ne').neg
  have B := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul q)).log QX.ne').div_const q
  convert A.add B using 1
  simp only [denD,id_eq, zero_sub,neg_div,neg_neg]
  field_simp [XX.ne',QX.ne',hq.1.ne',mul_ne_zero XX.ne' QX.ne']
  <;> ring

private theorem num_cont (p b : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1) :
    ContinuousOn (num p b) (Ico (0:ℝ) 1) := by
  intro x hx
  have V : ContinuousAt (fun z : ℝ => p+b*z) x := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have V' : ContinuousAt (fun z : ℝ => 1-(p+b*z)) x := continuousAt_const.sub V
  have P : 0<1-(p+b*x) := by nlinarith [mul_pos hb (sub_pos.mpr hx.2)]
  have G : ContinuousAt (fun z : ℝ => (1-p)*(log (1-p)-log (1-(p+b*z)))) x :=
    continuousAt_const.mul (continuousAt_const.sub (V'.log P.ne'))
  by_cases hP : p=0
  · have G0 : num 0 b = (fun z => log (1:ℝ)-log (1-(0+b*z))) := by
      funext z
      simp [num,FranklV22YZEarlyCountCurvature.KL]
    subst p
    rw [G0]
    exact (continuousAt_const.sub (V'.log P.ne')).continuousWithinAt
  · have N : 0<p+b*x := by
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp (Ne.symm hP)) (mul_nonneg hb.le hx.1)
    exact ((continuousAt_const.mul (continuousAt_const.sub (V.log N.ne'))).add G).continuousWithinAt

private theorem den_cont (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) : ContinuousOn (den q) (Ico (0:ℝ) 1) := by
  intro x hx
  have QX : 0<1-q*x := by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]
  have XX : 0<1-x := sub_pos.mpr hx.2
  have A : ContinuousAt (fun z : ℝ => 1-z) x := continuousAt_const.sub continuousAt_id
  have B : ContinuousAt (fun z : ℝ => 1-q*z) x := continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  exact (((A.log XX.ne').neg).add ((B.log QX.ne').div_const q)).continuousWithinAt

theorem denD_pos {q x : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) : 0<denD q x := by
  unfold denD
  apply div_pos (mul_pos (sub_pos.mpr hq.2) hx.1)
  exact mul_pos (sub_pos.mpr hx.2) (by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2])

theorem ratio_derivs_antitone (p b q : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hq : q∈Ioo (0:ℝ) 1) :
    AntitoneOn (fun x => numD p b x/denD q x) (Ioo (0:ℝ) 1) := by
  have ratio (x : ℝ) (X : x∈Ioo (0:ℝ) 1) :
      numD p b x/denD q x = (b^2/(1-q))*((1-x)/(1-p-b*x))*((1-q*x)/(p+b*x)) := by
    unfold numD denD
    have P := v01 p b x hp hb hpb X
    have hV : 1-p-b*x≠0 := by linarith [P.2]
    have hC : 1-q*x≠0 := by nlinarith [mul_pos hq.1 (sub_pos.mpr X.2),hq.2]
    field_simp [X.1.ne',(sub_pos.mpr X.2).ne',(sub_pos.mpr hq.2).ne',P.1.ne',hV,hC,
      mul_ne_zero (sub_pos.mpr X.2).ne' hC,mul_ne_zero P.1.ne' hV]
    <;> ring
  intro x X y Y XY
  dsimp only
  rw [ratio x X,ratio y Y]
  have PX := v01 p b x hp hb hpb X
  have PY := v01 p b y hp hb hpb Y
  have hVx : 0<1-p-b*x := by linarith [PX.2]
  have hVy : 0<1-p-b*y := by linarith [PY.2]
  have hCy : 0<1-q*y := by nlinarith [mul_pos hq.1 (sub_pos.mpr Y.2),hq.2]
  have A : (1-y)/(1-p-b*y) ≤ (1-x)/(1-p-b*x) := by
    apply (div_le_div_iff₀ hVy hVx).2
    nlinarith [mul_nonneg (sub_nonneg.mpr XY) (show 0≤1-p-b by linarith)]
  have B : (1-q*y)/(p+b*y) ≤ (1-q*x)/(p+b*x) := by
    apply (div_le_div_iff₀ PY.1 PX.1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr XY) (add_nonneg (mul_nonneg hq.1.le hp) hb.le)]
  have k : 0≤b^2/(1-q) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.2.le)
  have P := mul_le_mul A B (div_nonneg hCy.le PY.1.le) (div_nonneg (sub_nonneg.mpr X.2.le) hVx.le)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left P k

theorem exact_count_ratio_antitone (p b q : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hq : q∈Ioo (0:ℝ) 1) :
    AntitoneOn (fun x => num p b x/den q x) (Ioo (0:ℝ) 1) := by
  apply ratio_antitone_from_deriv_ratio _ _ _ _
  · simp [num,FranklV22YZEarlyCountCurvature.KL]
  · simp [den]
  · exact num_cont p b hp hb hpb
  · exact den_cont q hq
  · exact fun x hx => num_deriv p b x hp hb hpb hx
  · exact fun x hx => den_deriv q x hq hx
  · exact fun _ hx => denD_pos hq hx
  · exact ratio_derivs_antitone p b q hp hb hpb hq


open FranklV22YZEarlyTangent (A0 A0_derivative)
open scoped Topology
open Filter

noncomputable def secant (p b x : ℝ) := (binEntropy (p+b*x)-binEntropy p)/x
noncomputable def aux (q x : ℝ) := A0 x - A0 (q*x)

theorem secant_deriv (p b x : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (secant p b) (-num p b x/x^2) x := by
  have V : HasDerivAt (fun z : ℝ => p+b*z) b x := by
    convert (hasDerivAt_const x p).add ((hasDerivAt_id x).const_mul b) using 1 <;> simp
  have I := v01 p b x hp hb hpb hx
  have R := (hasDerivAt_binEntropy I.1.ne' I.2.ne).comp x V
  have W := (R.sub (hasDerivAt_const x (binEntropy p))).div (hasDerivAt_id x) hx.1.ne'
  convert W using 1
  simp only [Function.comp_apply,id_eq,sub_zero,mul_one,num,FranklV22YZEarlyCountCurvature.KL,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog]
  field_simp [hx.1.ne']
  <;> ring

theorem aux_deriv (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (aux q) (-den q x/x^2) x := by
  have A := A0_derivative x hx
  have I : q*x∈Ioo (0:ℝ) 1 := ⟨mul_pos hq.1 hx.1,by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]⟩
  have B := (A0_derivative (q*x) I).comp x ((hasDerivAt_id x).const_mul q)
  convert A.sub B using 1
  simp [den]
  field_simp [hq.1.ne',hx.1.ne']
  <;> ring

theorem den_pos {q x : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) : 0<den q x := by
  have inc : StrictMonoOn (den q) (Ico (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (den_cont q hq)
    rw [interior_Ico]
    intro y hy
    rw [(den_deriv q y hq hy).deriv]
    exact denD_pos hq hy
  simpa [den] using inc (by norm_num : (0:ℝ)∈Ico 0 1) ⟨hx.1.le,hx.2⟩ hx.1

theorem count_tangent_interior (p b q x : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    (num p b q/den q q)*(aux q x-aux q q)≤secant p b x-secant p b q := by
  let C := num p b q/den q q
  let F : ℝ → ℝ := fun y => secant p b y-C*aux q y
  have D (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) :
      HasDerivAt F ((C*den q y-num p b y)/y^2) y := by
    convert (secant_deriv p b y hp hb hpb hy).sub
      ((hasDerivAt_const y C).mul (aux_deriv q y hq hy)) using 1
    simp
    ring
  have R := exact_count_ratio_antitone p b q hp hb hpb hq
  have H : F q≤F x := by
    rcases le_total x q with L | U
    · have AM : AntitoneOn F (Icc x q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun y hy => (D y ⟨hx.1.trans_le hy.1,hy.2.trans_lt hq.2⟩).continuousAt.continuousWithinAt
        · intro y hy
          have h := interior_subset hy
          exact (D y ⟨hx.1.trans_le h.1,h.2.trans_lt hq.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have M : y∈Icc x q := interior_subset hy
          have Y : y∈Ioo (0:ℝ) 1 := ⟨hx.1.trans_le M.1,M.2.trans_lt hq.2⟩
          rw [(D y Y).deriv]
          have v := R Y hq M.2
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            ((le_div_iff₀ (den_pos hq Y)).1 v)) (sq_nonneg _)
      exact AM ⟨le_rfl,L⟩ ⟨L,le_rfl⟩ L
    · have AM : MonotoneOn F (Icc q x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun y hy => (D y ⟨hq.1.trans_le hy.1,hy.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
        · intro y hy
          have h := interior_subset hy
          exact (D y ⟨hq.1.trans_le h.1,h.2.trans_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have M : y∈Icc q x := interior_subset hy
          have Y : y∈Ioo (0:ℝ) 1 := ⟨hq.1.trans_le M.1,M.2.trans_lt hx.2⟩
          rw [(D y Y).deriv]
          have v := R hq Y M.1
          exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (den_pos hq Y)).1 v)) (sq_nonneg _)
      exact AM ⟨le_rfl,U⟩ ⟨U,le_rfl⟩ U
  dsimp [F,C] at H
  linarith [show (num p b q/den q q)*(aux q x-aux q q) =
      (num p b q/den q q)*aux q x-(num p b q/den q q)*aux q q by ring]


theorem count_tangent_closed (p b q x : ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioc (0:ℝ) 1) :
    (num p b q/den q q)*(aux q x-aux q q)≤secant p b x-secant p b q := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx'
  · let S : Set ℝ := Ioo 0 1
    have hc : (1:ℝ)∈closure S := by
      dsimp [S]
      rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
      exact ⟨by norm_num,le_rfl⟩
    haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hc
    have CA (z : ℝ) (nz : z≠0) : ContinuousAt A0 z := by
      unfold A0 FranklV10MaskedConstants.bitEntropy
      have G := FranklV10Coupling.entropyTerm_continuous
      exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div
        continuousAt_id nz
    have C1 : ContinuousAt (fun z : ℝ => q*z) 1 := continuousAt_const.mul continuousAt_id
    have C2 : ContinuousAt (fun z : ℝ => A0 (q*z)) 1 := by
      have CZ : ContinuousAt A0 ((fun z : ℝ => q*z) 1) := by
        simpa using CA q hq.1.ne'
      exact CZ.comp C1
    have L : ContinuousAt (fun z => (num p b q/den q q)*(aux q z-aux q q)) 1 := by
      unfold aux
      exact continuousAt_const.mul (((CA 1 one_ne_zero).sub C2).sub continuousAt_const)
    have R : ContinuousAt (fun z => secant p b z-secant p b q) 1 := by
      unfold secant
      have C3 : ContinuousAt (fun z : ℝ => p+b*z) 1 := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have C4 : ContinuousAt (fun z : ℝ => binEntropy (p+b*z)) 1 :=
        binEntropy_continuous.continuousAt.comp C3
      exact ((C4.sub continuousAt_const).div continuousAt_id one_ne_zero).sub continuousAt_const
    apply le_of_tendsto_of_tendsto (b := 𝓝[S] (1:ℝ)) L.continuousWithinAt R.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
    exact count_tangent_interior p b q z hp hb hpb hq hz
  · exact count_tangent_interior p b q x hp hb hpb hq ⟨hx.1,hx'⟩

open scoped BigOperators

theorem actual_count_off_fit_transport {ι : Type*} [Fintype ι]
    (p b q m : ℝ) (w x : ι→ℝ) (hp : 0≤p) (hb : 0<b) (hpb : p+b≤1)
    (hq : q∈Ioo (0:ℝ) 1) (hx : ∀ i,x i∈Icc 0 1)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*x i*A0 (x i)=m*A0 q) :
    binEntropy p+m*secant p b q-(num p b q/den q q)*
      ((∑ i,w i*x i*A0 (q*x i))-m*A0 (q*q)) ≤ ∑ i,w i*binEntropy (p+b*x i) := by
  let C := num p b q/den q q
  have E (i : ι) :
      w i*(C*(x i*A0 (x i)-x i*A0 (q*x i)-x i*aux q q))
      ≤ w i*(binEntropy (p+b*x i)-binEntropy p-x i*secant p b q) := by
    by_cases z : x i=0
    · simp [z]
    have H : x i∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne (hx i).1 (Ne.symm z),(hx i).2⟩
    have R := mul_le_mul_of_nonneg_left (count_tangent_closed p b q (x i) hp hb hpb hq H)
      (mul_nonneg (hw i) (hx i).1)
    have ID : x i*secant p b (x i)=binEntropy (p+b*x i)-binEntropy p := by
      unfold secant
      field_simp
    dsimp [aux] at R
    calc
      _ = (w i*x i)*(C*(A0 (x i)-A0 (q*x i)-(A0 q-A0 (q*q)))) := by unfold aux; ring
      _ ≤ (w i*x i)*(secant p b (x i)-secant p b q) := R
      _ = _ := by rw [mul_sub,mul_assoc,ID]; ring
  have SUM := Finset.sum_le_sum (s:=Finset.univ) fun i _ => E i
  have RowL (i : ι) :
      w i*(C*(x i*A0 (x i)-x i*A0 (q*x i)-x i*aux q q)) =
      C*(w i*x i*A0 (x i))-C*(w i*x i*A0 (q*x i))-C*aux q q*(w i*x i) := by ring
  have RowR (i : ι) : w i*(binEntropy (p+b*x i)-binEntropy p-x i*secant p b q) =
      w i*binEntropy (p+b*x i)-binEntropy p*w i-secant p b q*(w i*x i) := by ring
  simp_rw [RowL,RowR,Finset.sum_sub_distrib, ← Finset.mul_sum] at SUM
  rw [hm,he,hw1,mul_one] at SUM
  unfold aux at SUM
  change binEntropy p+m*secant p b q-C*((∑ i,w i*x i*A0 (q*x i))-m*A0 (q*q)) ≤ _
  linear_combination SUM


open FranklV22YZEarlyCountCurvature (V srcDen sourceKL mixedTangent)

noncomputable def kernel (a x y : ℝ) : ℝ := a*(x+y)+(1-2*a)*x*y
noncomputable def poolH (x y : ℝ) : ℝ :=
  0.03*binEntropy (kernel (1/4) x y)+0.97*binEntropy (kernel (1/8) x y)
noncomputable def fitH (q m y : ℝ) :=
  (1-m/q)*poolH 0 y+(m/q)*poolH q y
noncomputable def excess {ι : Type*} [Fintype ι] (q m : ℝ) (w x : ι→ℝ) :=
  (∑ i,w i*x i*A0 (q*x i))-m*A0 (q*q)

theorem actual_single_arity_tangent {ι : Type*} [Fintype ι]
    (a q m y : ℝ) (w x : ι→ℝ) (ha : a∈Ioc (0:ℝ) (1/2))
    (hq : q∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*x i*A0 (x i)=m*A0 q) :
    (1-m/q)*binEntropy (kernel a 0 y)+(m/q)*binEntropy (kernel a q y)
      -sourceKL a q y/srcDen q*excess q m w x
      ≤ ∑ i,w i*binEntropy (kernel a (x i) y) := by
  let p := a*y
  let b := a+(1-2*a)*y
  have P : 0≤p := mul_nonneg ha.1.le hy.1
  have B : 0<b := add_pos_of_pos_of_nonneg ha.1 (mul_nonneg (by linarith [ha.2]) hy.1)
  have PB : p+b≤1 := by
    dsimp [p,b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤1-a by linarith [ha.2])]
  have K := actual_count_off_fit_transport p b q m w x P B PB hq hx hw hw1 hm he
  have E (z : ℝ) : p+b*z=kernel a z y := by dsimp [p,b]; unfold kernel; ring
  have Z : p=kernel a 0 y := by simpa using E 0
  have S : num p b q=sourceKL a q y := by
    unfold num sourceKL
    rw [show p+b*q=V a q y by dsimp [p,b]; unfold V; ring]
  have D : den q q=srcDen q := by unfold den srcDen; rw [pow_two]
  simp_rw [secant,E,S,D,Z] at K
  unfold excess
  linarith [show m*((binEntropy (kernel a q y)-binEntropy (kernel a 0 y))/q)+
      binEntropy (kernel a 0 y)=(1-m/q)*binEntropy (kernel a 0 y)+(m/q)*binEntropy (kernel a q y) by ring]

theorem actual_mixed_arity_tangent {ι : Type*} [Fintype ι]
    (q m y : ℝ) (w x : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*x i*A0 (x i)=m*A0 q) :
    fitH q m y - mixedTangent q y*excess q m w x ≤ ∑ i,w i*poolH (x i) y := by
  have L := actual_single_arity_tangent (1/4) q m y w x (by norm_num) hq hy hx hw hw1 hm he
  have R := actual_single_arity_tangent (1/8) q m y w x (by norm_num) hq hy hx hw hw1 hm he
  have J := add_le_add (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ)≤0.03))
        (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤0.97))
  unfold fitH mixedTangent poolH
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum,Finset.mul_sum] at J
  have E (c a : ℝ) : (∑ i,c*(w i*binEntropy (kernel a (x i) y)))=
      ∑ i,w i*(c*binEntropy (kernel a (x i) y)) := by apply Finset.sum_congr rfl; intros; ring
  rw [E,E] at J
  linear_combination J


theorem poolH_comm (x y : ℝ) : poolH x y = poolH y x := by
  unfold poolH
  have E (a : ℝ) : kernel a x y=kernel a y x := by unfold kernel; ring
  simp only [E]

theorem actual_two_arm_mixed_offfit {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hm0 : 0≤m) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*x i*A0 (x i)=m*A0 q) :
    (1-m/q)*fitH q m 0+(m/q)*fitH q m q-
      (((1-m/q)*mixedTangent q 0+(m/q)*mixedTangent q q)+(∑ i,w i*mixedTangent q (x i)))*
        excess q m w x
      ≤ ∑ j,w j*(∑ i,w i*poolH (x i) (x j)) := by
  let r := m/q
  have r0 : 0≤r := div_nonneg hm0 hq.1.le
  have r1 : r≤1 := (div_le_iff₀ hq.1).2 (by simpa using hmq)
  have Qy (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :=
    actual_mixed_arity_tangent q m y w x hq hy hx hw hw1 hm he
  have G := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (Qy (x j) (hx j)) (hw j)
  have GR (j : ι) :
      w j*(fitH q m (x j)-mixedTangent q (x j)*excess q m w x) =
      (1-r)*(w j*poolH (x j) 0)+r*(w j*poolH (x j) q)-
        (excess q m w x)*(w j*mixedTangent q (x j)) := by
    unfold fitH
    rw [poolH_comm 0 (x j),poolH_comm q (x j)]
    dsimp [r]
    ring
  simp_rw [GR,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at G
  have A := add_le_add
    (mul_le_mul_of_nonneg_left (Qy 0 (by norm_num)) (sub_nonneg.mpr r1))
    (mul_le_mul_of_nonneg_left (Qy q ⟨hq.1.le,hq.2.le⟩) r0)
  dsimp only [r] at G A
  linear_combination G + A


open FranklV22YZEarlyCountCurvature (mixedC original_mixed_count_variance)

theorem actual_B5_mixed_count_transport {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hM : m∈Ioo (0:ℝ) 1) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*x i*A0 (x i)=m*A0 q)
    (hfit : (∑ i,w i*FranklV10MaskedConstants.bitEntropy (x i))=
       m*FranklV10MaskedConstants.bitEntropy q/q)
    (hD : 0≤excess q m w x) :
    let C := 2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))-
      mixedC q*max 0 (m*(1-m)-(FranklV10MaskedConstants.bitEntropy m-
        m*FranklV10MaskedConstants.bitEntropy q/q)/2)
    (1-m/q)*fitH q m 0+(m/q)*fitH q m q-C*excess q m w x
      ≤ ∑ j,w j*(∑ i,w i*poolH (x i) (x j)) := by
  let r := m/q
  let wf : Bool→ℝ := fun b => if b then r else 1-r
  let xf : Bool→ℝ := fun b => if b then q else 0
  have r0 : 0≤r := div_nonneg hM.1.le hq.1.le
  have r1 : r≤1 := (div_le_iff₀ hq.1).2 (by simpa using hmq)
  have wh (b : Bool) : 0≤wf b := by cases b <;> simp [wf,r0,sub_nonneg.mpr r1]
  have xh (b : Bool) : xf b∈Icc (0:ℝ) 1 := by cases b <;> simp [xf,hq.1.le,hq.2.le]
  have wh1 : ∑ b,wf b=1 := by simp [Fintype.sum_bool,wf]
  have xm : ∑ b,wf b*xf b=m := by
    simp [Fintype.sum_bool,wf,xf,r,hq.1.ne']
  have ex : (∑ b,wf b*FranklV10MaskedConstants.bitEntropy (xf b))=
       m*FranklV10MaskedConstants.bitEntropy q/q := by
    simp [Fintype.sum_bool,wf,xf,r,FranklV10MaskedConstants.bitEntropy,FranklV10Coupling.entropyTerm]
    ring
  have E := original_mixed_count_variance q m w x hq hx hw hw1 hm hM hfit
  have B := original_mixed_count_variance q m wf xf hq xh wh wh1 xm hM ex
  simp [Fintype.sum_bool,wf,xf,r] at B
  have Cmp : (((1-m/q)*mixedTangent q 0+(m/q)*mixedTangent q q)+∑ i,w i*mixedTangent q (x i)) ≤
      2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))-
      mixedC q*max 0 (m*(1-m)-(FranklV10MaskedConstants.bitEntropy m-
        m*FranklV10MaskedConstants.bitEntropy q/q)/2) := by
    linarith only [E,B]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right Cmp hD) _).trans
    (actual_two_arm_mixed_offfit q m w x hq hM.1.le hmq hx hw hw1 hm he)

end FranklV22YZEarlyCountSlope
#print axioms FranklV22YZEarlyCountSlope.actual_B5_mixed_count_transport
#print axioms FranklV22YZEarlyCountSlope.actual_mixed_arity_tangent
#print axioms FranklV22YZEarlyCountSlope.actual_count_off_fit_transport
#print axioms FranklV22YZEarlyCountSlope.count_tangent_interior
#print axioms FranklV22YZEarlyCountSlope.exact_count_ratio_antitone
#print axioms FranklV22YZEarlyCountSlope.ratio_antitone_from_deriv_ratio
