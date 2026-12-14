import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Suite.FranklV10MaskedBase
import Suite.FranklV22YZEarlyTangent
namespace FranklV22YZEarlyHingeContrast
open Real Set
noncomputable def L (x : ℝ) := -Real.log (1-x)
noncomputable def H (q x : ℝ) := L (q*x) - q*(1-x)/(1-q*x)*L x
theorem L_deriv {x : ℝ} (hx : x<1) : HasDerivAt L (1/(1-x)) x := by
  unfold L
  convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (by linarith : 1-x≠0) |>.neg using 1
  simp [neg_div,one_div]
theorem H_deriv {q x : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (H q) (q*(1-q)*L x/(1-q*x)^2) x := by
  have hprod : q*x<1 := by
    nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]
  have D := (hasDerivAt_const x q).mul (hasDerivAt_id x)
  have A := (L_deriv hprod).comp x D
  have B := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have N := (hasDerivAt_const x q).mul B
  have Z := (hasDerivAt_const x (1:ℝ)).sub D
  have R := N.div Z (by linarith : 1-q*x≠0)
  have O := R.mul (L_deriv hx.2)
  have P := A.sub O
  convert P using 1
  simp
  have X : 1-x≠0 := sub_ne_zero.mpr (Ne.symm hx.2.ne)
  have Q : 1-q*x≠0 := sub_ne_zero.mpr (Ne.symm hprod.ne)
  have Y : (1-q*x)*(1-x)≠0 := mul_ne_zero Q X
  field_simp [X,Q,Y]
  <;> ring
theorem H_strictMonoOn {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    StrictMonoOn (H q) (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    exact (H_deriv hq hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(H_deriv hq hx).deriv]
    apply div_pos
    · apply mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2))
      unfold L
      exact neg_pos.mpr (log_neg (by linarith [hx.2]) (by linarith [hx.1]))
    · apply sq_pos_of_ne_zero
      have hp : q*x<1 := by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]
      linarith

private theorem slope_witness {f d : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (D : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    ∃ x ∈ Ioo a b, d x = (f b-f a)/(b-a) := by
  have C : ContinuousOn f (Icc a b) := fun x hx => (D x hx).continuousAt.continuousWithinAt
  have G : DifferentiableOn ℝ f (Ioo a b) := fun x hx =>
    (D x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,E⟩ := exists_deriv_eq_slope f hab C G
  exact ⟨x,hx,(D x ⟨hx.1.le,hx.2.le⟩).deriv.symm.trans E⟩

/-- If positive second derivative persists to the right, the function with
a zero tangent at A and a zero at B cannot rise above zero to the left of B. -/
theorem weighted_tangent_remainder_sign {f d₁ d₂ w : ℝ→ℝ} {l a b : ℝ} (hla : l≤a) (hab : a<b)
    (F : ∀ x ∈ Icc l b, HasDerivAt f (w x*d₁ x) x)
    (D : ∀ x ∈ Icc l b, HasDerivAt d₁ (w x*d₂ x) x)
    (W : ∀ x ∈ Icc l b, 0<w x)
    (pos : ∀ {x y}, x∈Icc l b → y∈Icc l b → x<y → 0<d₂ x → 0<d₂ y)
    (ha : f a=0) (hb : f b=0) (hda : d₁ a=0) {x : ℝ} (hx : x∈Icc l b) :
    f x≤0 := by
  by_contra! Hx
  have xlt : x<b := hx.2.lt_of_ne (by intro E; rw [E,hb] at Hx; exact (lt_irrefl _) Hx)
  rcases lt_trichotomy x a with xa | xa | xa
  · obtain ⟨p,hp,Ep⟩ := slope_witness xa (fun y hy => F y ⟨hx.1.trans hy.1,hy.2.trans hab.le⟩)
    have pd : d₁ p<0 := by
      have pd' : w p*d₁ p<0 := by
        rw [Ep,ha]
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr xa)
      by_contra! k
      exact (not_lt_of_ge (mul_nonneg (W p ⟨hx.1.trans hp.1.le,hp.2.le.trans hab.le⟩).le k)) pd'
    obtain ⟨u,hu,Eu⟩ := slope_witness hp.2
      (fun y hy => D y ⟨hx.1.trans (hp.1.le.trans hy.1),hy.2.trans hab.le⟩)
    have ud : 0<d₂ u := by
      apply (mul_pos_iff_of_pos_left (W u ⟨hx.1.trans (hp.1.le.trans hu.1.le),hu.2.le.trans hab.le⟩)).mp
      rw [Eu,hda]
      exact div_pos (by linarith) (sub_pos.mpr hp.2)
    obtain ⟨v,hv,Ev⟩ := slope_witness hab (fun y hy => F y ⟨hla.trans hy.1,hy.2⟩)
    obtain ⟨k,hk,Ek⟩ := slope_witness hv.1
      (fun y hy => D y ⟨hla.trans hy.1,hy.2.trans hv.2.le⟩)
    have wd := pos ⟨hx.1.trans (hp.1.le.trans hu.1.le),hu.2.le.trans hab.le⟩
      ⟨hla.trans hk.1.le,hk.2.le.trans hv.2.le⟩ (hu.2.trans hk.1) ud
    have vd0 : w v*d₁ v=0 := by rw [Ev,ha,hb,sub_self,zero_div]
    have vd := (mul_eq_zero.mp vd0).resolve_left (W v ⟨hla.trans hv.1.le,hv.2.le⟩).ne'
    have wd' := mul_pos (W k ⟨hla.trans hk.1.le,hk.2.le.trans hv.2.le⟩) wd
    rw [Ek,hda,vd,sub_self,zero_div] at wd'
    exact (lt_irrefl _) wd'
  · rw [xa,ha] at Hx
    exact (lt_irrefl _) Hx
  · obtain ⟨p,hp,Ep⟩ := slope_witness xa (fun y hy => F y ⟨hla.trans hy.1,hy.2.trans xlt.le⟩)
    have pd : 0<d₁ p := by
      apply (mul_pos_iff_of_pos_left (W p ⟨hla.trans hp.1.le,hp.2.le.trans xlt.le⟩)).mp
      rw [Ep,ha,sub_zero]
      exact div_pos Hx (sub_pos.mpr xa)
    obtain ⟨u,hu,Eu⟩ := slope_witness hp.1
      (fun y hy => D y ⟨hla.trans hy.1,hy.2.trans (hp.2.le.trans xlt.le)⟩)
    have ud : 0<d₂ u := by
      apply (mul_pos_iff_of_pos_left (W u ⟨hla.trans hu.1.le,hu.2.le.trans (hp.2.le.trans xlt.le)⟩)).mp
      rw [Eu,hda,sub_zero]
      exact div_pos pd (sub_pos.mpr hp.1)
    obtain ⟨v,hv,Ev⟩ := slope_witness xlt (fun y hy => F y ⟨hx.1.trans hy.1,hy.2⟩)
    have pv : p<v := hp.2.trans hv.1
    obtain ⟨k,hk,Ek⟩ := slope_witness pv
      (fun y hy => D y ⟨hla.trans (hp.1.le.trans hy.1),hy.2.trans hv.2.le⟩)
    have wd := pos ⟨hla.trans hu.1.le,hu.2.le.trans (hp.2.le.trans xlt.le)⟩
      ⟨hla.trans (hp.1.le.trans hk.1.le),hk.2.le.trans hv.2.le⟩ (hu.2.trans hk.1) ud
    have vd : d₁ v≤0 := by
      have vd' : w v*d₁ v<0 := by
        rw [Ev,hb,zero_sub]
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr xlt)
      by_contra! k
      exact (not_lt_of_ge (mul_pos (W v ⟨hx.1.trans hv.1.le,hv.2.le⟩) k).le) vd'
    have wd' : 0 < (d₁ v-d₁ p)/(v-p) := Ek ▸ mul_pos
      (W k ⟨hla.trans (hp.1.le.trans hk.1.le),hk.2.le.trans hv.2.le⟩) wd
    have bad : (d₁ v-d₁ p)/(v-p)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr pv.le)
    exact (not_lt_of_ge bad) wd'


open FranklV22YZEarlyTangent (A0 A0_derivative)

noncomputable def hingeU (a q x : ℝ) : ℝ :=
  a/x-a/q-(a/L q)*(A0 x-A0 q)

noncomputable def pooledV (q x : ℝ) : ℝ :=
  A0 (q*x)-A0 (q*q)-(L (q*q)/(q*L q))*(A0 x-A0 q)

noncomputable def U₁ (a q x : ℝ) : ℝ := a/L x-a/L q
noncomputable def V₁ (q x : ℝ) : ℝ :=
  L (q*x)/(q*L x)-L (q*q)/(q*L q)

theorem L_pos {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : 0<L x :=
  neg_pos.mpr (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1]))

private theorem mix_in (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    q*x ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hq.1 hx.1, by nlinarith [mul_pos hq.1 (sub_pos.mpr hx.2),hq.2]⟩

theorem U_deriv (a q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (hingeU a q) ((-L x/x^2)*U₁ a q x) x := by
  have P := (hasDerivAt_const x a).div (hasDerivAt_id x) hx.1.ne'
  have R := (A0_derivative x hx).sub (hasDerivAt_const x (A0 q))
  have T := ((P.sub (hasDerivAt_const x (a/q))).sub ((hasDerivAt_const x (a/L q)).mul R))
  convert T using 1
  simp only [U₁,L,id_eq,zero_mul,mul_one,sub_zero,zero_add,zero_sub,neg_neg]
  have NQ : log (1-q)≠0 := (log_neg (sub_pos.mpr hq.2) (by linarith [hq.1])).ne
  have NX : log (1-x)≠0 := (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).ne
  field_simp [hx.1.ne',NX,NQ]
  <;> ring

theorem V_deriv (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (pooledV q) ((-L x/x^2)*V₁ q x) x := by
  have P := (A0_derivative (q*x) (mix_in q x hq hx)).comp x
    ((hasDerivAt_const x q).mul (hasDerivAt_id x))
  have R := (A0_derivative x hx).sub (hasDerivAt_const x (A0 q))
  have T := ((P.sub (hasDerivAt_const x (A0 (q*q)))).sub
    ((hasDerivAt_const x (L (q*q)/(q*L q))).mul R))
  convert T using 1
  simp only [V₁,L,id_eq,zero_mul,mul_one,sub_zero,zero_add,zero_sub,neg_neg]
  have NQ : log (1-q)≠0 := (log_neg (sub_pos.mpr hq.2) (by linarith [hq.1])).ne
  have NX : log (1-x)≠0 := (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).ne
  field_simp [hq.1.ne',hx.1.ne',NX,NQ]
  <;> ring

theorem U₁_deriv (a q x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (U₁ a q) (-a/((1-x)*(L x)^2)) x := by
  have I := (hasDerivAt_const x a).div (L_deriv hx.2) (L_pos hx).ne'
  convert (I.sub (hasDerivAt_const x (a/L q))) using 1
  have hX : 1-x≠0 := (sub_pos.mpr hx.2).ne'
  simp
  field_simp [hX,(L_pos hx).ne',mul_ne_zero hX (pow_ne_zero 2 (L_pos hx).ne')]
  <;> ring

theorem V₁_deriv (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (V₁ q) (-H q x/(q*(1-x)*(L x)^2)) x := by
  have I := (L_deriv (mix_in q x hq hx).2).comp x
    ((hasDerivAt_const x q).mul (hasDerivAt_id x))
  have N := (hasDerivAt_const x q).mul (L_deriv hx.2)
  have J := I.div N (mul_pos hq.1 (L_pos hx)).ne'
  convert (J.sub (hasDerivAt_const x (L (q*q)/(q*L q)))) using 1
  simp [H]
  have X : 1-x≠0 := (sub_pos.mpr hx.2).ne'
  have Y : 1-q*x≠0 := (sub_pos.mpr (mix_in q x hq hx).2).ne'
  field_simp [X,Y,hq.1.ne',(L_pos hx).ne',mul_ne_zero Y X,
    mul_ne_zero X Y,mul_ne_zero hq.1.ne' X]
  <;> ring


theorem H_pos {q x : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) : 0<H q x := by
  have K := Real.strictConcaveOn_negMulLog.2
    (show 1-x ∈ Ici (0:ℝ) from (sub_pos.mpr hx.2).le)
    (show 1 ∈ Ici (0:ℝ) by norm_num)
    (show 1-x ≠ 1 by linarith [hx.1]) hq.1 (sub_pos.mpr hq.2) (show q+(1-q)=1 by ring)
  simp only [smul_eq_mul] at K
  rw [show q*(1-x)+(1-q)*1=1-q*x by ring] at K
  simp [Real.negMulLog] at K
  unfold H L
  apply sub_pos.mpr
  have Z := sub_pos.mpr (mix_in q x hq hx).2
  calc
    q*(1-x)/(1-q*x)*(-log (1-x)) =
        q*(1-x)*(-log (1-x))/(1-q*x) := by ring
    _ < -log (1-q*x) := by
      apply (div_lt_iff₀ Z).2
      nlinarith

private theorem L_strict {x y : ℝ} (xy : x<y) (hy : y<1) : L x<L y := by
  unfold L
  exact neg_lt_neg (log_lt_log (sub_pos.mpr hy) (by linarith))

private theorem neg_slope_anti {f d : ℝ→ℝ} {x y : ℝ} (xy : x<y)
    (D : ∀ z∈Icc x y,HasDerivAt f (d z) z)
    (N : ∀ z∈Ioo x y,d z<0) : f y<f x := by
  obtain ⟨p,hp,h⟩ := slope_witness xy D
  have Hp := N p hp
  rw [h] at Hp
  by_contra! e
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr e) (sub_pos.mpr xy).le)) Hp

theorem V₁_pos_below (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) q) :
    0<V₁ q x := by
  have anti := neg_slope_anti hx.2
    (fun z hz => V₁_deriv q z hq ⟨hx.1.trans_le hz.1,hz.2.trans_lt hq.2⟩)
    (fun z hz => div_neg_of_neg_of_pos
      (neg_neg_of_pos (H_pos hq ⟨hx.1.trans hz.1,hz.2.trans hq.2⟩))
      (mul_pos (mul_pos hq.1 (sub_pos.mpr (hz.2.trans hq.2)))
       (pow_pos (L_pos ⟨hx.1.trans hz.1,hz.2.trans hq.2⟩) _)))
  simpa [V₁] using anti

theorem pooledV_pos_below (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) q) :
    0<pooledV q x := by
  have anti := neg_slope_anti hx.2
    (fun z hz => V_deriv q z hq ⟨hx.1.trans_le hz.1,hz.2.trans_lt hq.2⟩)
    (fun z hz => mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos (L_pos ⟨hx.1.trans hz.1,hz.2.trans hq.2⟩))
        (pow_pos (hx.1.trans hz.1) _))
      (V₁_pos_below q z hq ⟨hx.1.trans hz.1,hz.2⟩))
  simpa [pooledV] using anti

theorem hingeU_pos_below (a q x : ℝ) (ha : 0<a) (hq : q∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) q) : 0<hingeU a q x := by
  have anti := neg_slope_anti hx.2
    (fun z hz => U_deriv a q z hq ⟨hx.1.trans_le hz.1,hz.2.trans_lt hq.2⟩)
    (fun z hz => mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos (L_pos ⟨hx.1.trans hz.1,hz.2.trans hq.2⟩))
        (pow_pos (hx.1.trans hz.1) _))
      (sub_pos.mpr (div_lt_div_of_pos_left ha (L_pos ⟨hx.1.trans hz.1,hz.2.trans hq.2⟩)
        (L_strict hz.2 hq.2))))
  simpa [hingeU] using anti


noncomputable def hingeSharp (a q : ℝ) : ℝ := hingeU a q a / pooledV q a

theorem hingeSharp_pos (a q : ℝ) (hq : q∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) q) :
    0<hingeSharp a q :=
  div_pos (hingeU_pos_below a q a ha.1 hq ha) (pooledV_pos_below q a hq ha)

theorem hinge_tangent_sharp_interior (a q x : ℝ) (hq : q∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) q) (hx : x∈Ico a 1) :
    hingeU a q x ≤ hingeSharp a q * pooledV q x := by
  let c := hingeSharp a q
  let l := -max q x
  let b := -a
  let F : ℝ → ℝ := fun z => hingeU a q (-z)-c*pooledV q (-z)
  let D₁ : ℝ → ℝ := fun z => U₁ a q (-z)-c*V₁ q (-z)
  let W : ℝ → ℝ := fun z => L (-z)/(-z)^2
  let D₂ : ℝ → ℝ := fun z =>
    (a-c/q*H q (-z))*(-z)^2/((1+z)*(L (-z))^3)
  have cp : 0<c := hingeSharp_pos a q hq ha
  have hlt : max q x < (1:ℝ) := max_lt hq.2 hx.2
  have domain (z : ℝ) (hz : z∈Icc l b) : -z∈Ioo (0:ℝ) 1 := by
    change -(max q x)≤z ∧ z≤-a at hz
    exact ⟨by linarith [hz.2,ha.1],by linarith [hz.1, hlt]⟩
  have FF (z : ℝ) (hz : z∈Icc l b) : HasDerivAt F (W z*D₁ z) z := by
    have H := ((U_deriv a q (-z) hq (domain z hz)).sub
      ((hasDerivAt_const (-z) c).mul (V_deriv q (-z) hq (domain z hz)))).comp z (hasDerivAt_neg z)
    convert H using 1
    simp [W,D₁]
    ring
  have DD (z : ℝ) (hz : z∈Icc l b) : HasDerivAt D₁ (W z*D₂ z) z := by
    have H := ((U₁_deriv a q (-z) (domain z hz)).sub
      ((hasDerivAt_const (-z) c).mul (V₁_deriv q (-z) hq (domain z hz)))).comp z (hasDerivAt_neg z)
    convert H using 1
    simp only [W,D₂,zero_mul,zero_add,neg_neg,sub_neg_eq_add,mul_neg]
    have ZZ : 1+z≠0 := by linarith [(domain z hz).2]
    have NZ : z≠0 := by linarith [(domain z hz).1]
    have NZ' : -z≠0 := neg_ne_zero.mpr NZ
    have LZ := (L_pos (domain z hz)).ne'
    have qN := hq.1.ne'
    have ZL : (1+z)*(L (-z))^2≠0 := mul_ne_zero ZZ (pow_ne_zero 2 LZ)
    have QZL : q*(1+z)*(L (-z))^2≠0 := mul_ne_zero (mul_ne_zero qN ZZ) (pow_ne_zero 2 LZ)
    field_simp [ZZ,NZ,NZ',LZ,qN,ZL,QZL]
    <;> ring
  have WP (z : ℝ) (hz : z∈Icc l b) : 0<W z :=
    div_pos (L_pos (domain z hz)) (pow_pos (domain z hz).1 _)
  have Dcmp (z : ℝ) (hz : z∈Icc l b) : 0<D₂ z ↔ 0<a-c/q*H q (-z) := by
    unfold D₂
    have Z : 0<1+z := by linarith [(domain z hz).2]
    have LP : 0<(1+z)*(L (-z))^3 := mul_pos Z (pow_pos (L_pos (domain z hz)) _)
    exact (div_pos_iff_of_pos_right LP).trans (mul_pos_iff_of_pos_right (pow_pos (domain z hz).1 _))
  have DP {u v : ℝ} (hu : u∈Icc l b) (hv : v∈Icc l b) (huv : u<v) (upu : 0<D₂ u) :
      0<D₂ v := by
    apply (Dcmp v hv).2
    have U := (Dcmp u hu).1 upu
    have E := H_strictMonoOn hq (domain v hv) (domain u hu) (neg_lt_neg huv)
    linarith [mul_le_mul_of_nonneg_left E.le (div_nonneg cp.le hq.1.le)]
  have Fz : F (-q)=0 := by simp [F,hingeU,pooledV]
  have Dz : D₁ (-q)=0 := by simp [D₁,U₁,V₁]
  have Fb : F b=0 := by
    have V := pooledV_pos_below q a hq ha
    dsimp [F,b,c,hingeSharp]
    rw [neg_neg,div_mul_cancel₀ _ V.ne',sub_self]
  have Ex : -x∈Icc l b := ⟨neg_le_neg (le_max_right _ _),neg_le_neg hx.1⟩
  have K := weighted_tangent_remainder_sign
    (neg_le_neg (le_max_left q x)) (neg_lt_neg ha.2) FF DD WP (fun h₁ h₂ h₃ h₄ => DP h₁ h₂ h₃ h₄)
    Fz Fb Dz Ex
  simpa [F,c,sub_nonpos] using K


noncomputable def hingeResidual (a q x : ℝ) : ℝ :=
  min 1 (a/x)-a/q-(a/L q)*(A0 x-A0 q)

theorem hinge_residual_actual_open (a q x : ℝ) (hq : q∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) q) (hx : x∈Ioo (0:ℝ) 1) :
    hingeResidual a q x ≤ hingeSharp a q*pooledV q x := by
  rcases le_total a x with ax | xa
  · have hax : a/x≤1 := (div_le_iff₀ hx.1).2 (by simpa using ax)
    simpa [hingeResidual,hingeU,min_eq_right hax] using
      hinge_tangent_sharp_interior a q x hq ha ⟨ax,hx.2⟩
  · rcases eq_or_lt_of_le xa with rfl | xa
    · have H := hinge_tangent_sharp_interior x q x hq ha ⟨le_rfl,ha.2.trans hq.2⟩
      simpa [hingeResidual,hingeU,div_self ha.1.ne'] using H
    have AX : A0 a ≤ A0 x := (neg_slope_anti xa
      (fun z hz => A0_derivative z ⟨hx.1.trans_le hz.1,hz.2.trans_lt (ha.2.trans hq.2)⟩)
      (fun z hz =>
        div_neg_of_neg_of_pos
          (log_neg (sub_pos.mpr (hz.2.trans (ha.2.trans hq.2))) (by linarith [hx.1.trans hz.1]))
          (pow_pos (hx.1.trans hz.1) _))).le
    have PV : pooledV q a ≤ pooledV q x := (neg_slope_anti xa
      (fun z hz => V_deriv q z hq ⟨hx.1.trans_le hz.1,hz.2.trans_lt (ha.2.trans hq.2)⟩)
      (fun z hz => mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (neg_neg_of_pos (L_pos ⟨hx.1.trans hz.1,hz.2.trans (ha.2.trans hq.2)⟩))
          (pow_pos (hx.1.trans hz.1) _))
        (V₁_pos_below q z hq ⟨hx.1.trans hz.1,hz.2.trans ha.2⟩))).le
    have mx : 1≤a/x := (le_div_iff₀ hx.1).2 (by simpa using xa.le)
    have R : hingeResidual a q x ≤ hingeU a q a := by
      unfold hingeResidual hingeU
      rw [min_eq_left mx,div_self ha.1.ne']
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right AX _) (div_nonneg ha.1.le (L_pos hq).le)
    exact R.trans ((hinge_tangent_sharp_interior a q a hq ha ⟨le_rfl,ha.2.trans hq.2⟩).trans
      (mul_le_mul_of_nonneg_left PV (hingeSharp_pos a q hq ha).le))


open scoped Topology
open Filter

theorem hinge_residual_actual (a q x : ℝ) (hq : q∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) q) (hx : x∈Ioc (0:ℝ) 1) :
    hingeResidual a q x ≤ hingeSharp a q*pooledV q x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx'
  · let S : Set ℝ := Ioo 0 1
    have hcl : (1:ℝ) ∈ closure S := by
      dsimp [S]
      rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
      exact ⟨by norm_num,le_rfl⟩
    haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have CA (z : ℝ) (nz : z≠0) : ContinuousAt A0 z := by
      unfold A0 FranklV10MaskedConstants.bitEntropy
      have G := FranklV10Coupling.entropyTerm_continuous
      exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div
        continuousAt_id nz
    have LH : ContinuousAt (hingeResidual a q) 1 := by
      unfold hingeResidual
      exact (((continuousAt_const.min (continuousAt_const.div continuousAt_id one_ne_zero)).sub
        continuousAt_const).sub (continuousAt_const.mul ((CA 1 one_ne_zero).sub continuousAt_const)))
    have RH : ContinuousAt (fun z => hingeSharp a q*pooledV q z) 1 := by
      unfold pooledV
      have C1 : ContinuousAt (fun z : ℝ => q*z) 1 := continuousAt_const.mul continuousAt_id
      have C2 : ContinuousAt (fun z : ℝ => A0 (q*z)) 1 := by
        have C0 : ContinuousAt A0 ((fun z : ℝ => q*z) 1) := by
          simpa using CA q hq.1.ne'
        exact C0.comp C1
      exact continuousAt_const.mul ((C2.sub continuousAt_const).sub
        (continuousAt_const.mul ((CA 1 one_ne_zero).sub continuousAt_const)))
    apply le_of_tendsto_of_tendsto (b := 𝓝[S] (1:ℝ)) LH.continuousWithinAt RH.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
    exact hinge_residual_actual_open a q z hq ha hz
  · exact hinge_residual_actual_open a q x hq ha ⟨hx.1,hx'⟩


open scoped BigOperators

/-- Exact lower hinge payment for every finite original forecast law at its entropy fit.
The coefficient is the literal secant defect of the original source, not an assumed bound. -/
theorem actual_early_hinge_transport {ι : Type*} [Fintype ι]
    (a q m : ℝ) (w p : ι→ℝ) (hq : q∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) q)
    (hp : ∀ i,p i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hm : ∑ i,w i*p i=m) (hfit : ∑ i,w i*p i*A0 (p i)=m*A0 q) :
    a*(1-m/q)-hingeSharp a q*((∑ i,w i*p i*A0 (q*p i))-m*A0 (q*q))
      ≤ ∑ i,w i*max 0 (a-p i) := by
  have A (i : ι) :
      w i*(p i*hingeResidual a q (p i))≤hingeSharp a q*(w i*(p i*pooledV q (p i))) := by
    by_cases hp0 : p i=0
    · simp [hp0]
    have hp' : p i∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne (hp i).1 (Ne.symm hp0),(hp i).2⟩
    have H := mul_le_mul_of_nonneg_left (hinge_residual_actual a q (p i) hq ha hp')
      (mul_nonneg (hw i) (hp i).1)
    convert H using 1 <;> ring
  have HR := Finset.sum_le_sum (s := Finset.univ) (fun i _ => A i)
  rw [← Finset.mul_sum] at HR
  have RowL (i : ι) : w i*(p i*hingeResidual a q (p i)) =
      w i*min (p i) a-(a/q)*(w i*p i)-(a/L q)*(w i*p i*A0 (p i)-A0 q*(w i*p i)) := by
    unfold hingeResidual
    have ID : p i*min 1 (a/p i)=min (p i) a := by
      rcases eq_or_lt_of_le (hp i).1 with h|h
      · rw [← h,min_eq_left ha.1.le,zero_mul]
      · rcases le_total a (p i) with e|e
        · rw [min_eq_right e,min_eq_right ((div_le_iff₀ h).2 (by simpa using e))]
          field_simp
        · rw [min_eq_left e,min_eq_left ((le_div_iff₀ h).2 (by simpa using e)),mul_one]
    calc
      _ = w i * (p i * min 1 (a/p i))-(a/q)*(w i*p i)-
          (a/L q)*(w i*p i*A0 (p i)-A0 q*(w i*p i)) := by ring
      _ = _ := by rw [ID]
  have R (i : ι) : w i*(p i*pooledV q (p i)) =
      w i*p i*A0 (q*p i)-A0 (q*q)*(w i*p i)-
      (L (q*q)/(q*L q))*(w i*p i*A0 (p i)-A0 q*(w i*p i)) := by unfold pooledV; ring
  simp_rw [RowL,R,Finset.sum_sub_distrib,← Finset.mul_sum] at HR
  have C : (∑ i,(w i*p i*A0 (p i)-A0 q*(w i*p i)))=0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hm,hfit]
    ring
  simp only [hm,C,mul_zero,sub_zero] at HR
  have E (i : ι) : w i*max 0 (a-p i)=a*w i-w i*min (p i) a := by
    rcases le_total a (p i) with e|e
    · rw [max_eq_left (sub_nonpos.mpr e),min_eq_right e]; ring
    · rw [max_eq_right (sub_nonneg.mpr e),min_eq_left e]; ring
  simp_rw [E,Finset.sum_sub_distrib,← Finset.mul_sum,hw1,mul_one]
  linarith only [HR,show a*(1-m/q)=a-(a/q)*m by ring]


theorem actual_early_hinge_009 {ι : Type*} [Fintype ι]
    (q m : ℝ) (w p : ι→ℝ) (hq : q∈Ioo (0.09:ℝ) 1)
    (hp : ∀ i,p i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hm : ∑ i,w i*p i=m)
    (hfit : ∑ i,w i*FranklV10MaskedConstants.bitEntropy (p i)=
      m*FranklV10MaskedConstants.bitEntropy q/q) :
    0.045*(1-m/q)-(0.50*hingeSharp 0.09 q)*
        ((∑ i,w i*p i*A0 (q*p i))-m*A0 (q*q))
      ≤ ∑ i,w i*(0.50*max 0 (0.09-p i)) := by
  have E (i : ι) : w i*p i*A0 (p i) =
      w i*FranklV10MaskedConstants.bitEntropy (p i) := by
    unfold A0
    by_cases z : p i=0
    · simp [z,FranklV10MaskedConstants.bitEntropy,FranklV10Coupling.entropyTerm]
    · field_simp <;> ring
  have fit : ∑ i,w i*p i*A0 (p i)=m*A0 q := by
    simp_rw [E]
    simpa [A0,mul_div_assoc] using hfit
  have R := actual_early_hinge_transport 0.09 q m w p
      ⟨by linarith [hq.1],hq.2⟩ ⟨by norm_num,hq.1⟩ hp hw hw1 hm fit
  have R' := mul_le_mul_of_nonneg_left R (show (0:ℝ)≤0.50 by norm_num)
  rw [Finset.mul_sum] at R'
  convert R' using 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring


theorem pooledV_nonneg (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioc (0:ℝ) 1) :
    0≤pooledV q x := by
  have interior (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : 0≤pooledV q x := by
    rcases lt_trichotomy x q with lt | eq | gt
    · exact (pooledV_pos_below q x hq ⟨hx.1,lt⟩).le
    · rw [eq]; simp [pooledV]
    · have hneg (z : ℝ) (hz : z∈Ioo q 1) : V₁ q z<0 := by
        have A := neg_slope_anti hz.1
          (fun u hu => V₁_deriv q u hq ⟨hq.1.trans_le hu.1,hu.2.trans_lt hz.2⟩)
          (fun u hu => div_neg_of_neg_of_pos
            (neg_neg_of_pos (H_pos hq ⟨hq.1.trans hu.1,hu.2.trans hz.2⟩))
            (mul_pos (mul_pos hq.1 (sub_pos.mpr (hu.2.trans hz.2)))
             (pow_pos (L_pos ⟨hq.1.trans hu.1,hu.2.trans hz.2⟩) _)))
        simpa [V₁] using A
      obtain ⟨z,hz,E⟩ := slope_witness gt
        (fun u hu => V_deriv q u hq ⟨hq.1.trans_le hu.1,hu.2.trans_lt hx.2⟩)
      have P : 0<(-L z/z^2)*V₁ q z := mul_pos_of_neg_of_neg
        (div_neg_of_neg_of_pos (neg_neg_of_pos (L_pos ⟨hq.1.trans hz.1,hz.2.trans hx.2⟩))
          (pow_pos (hq.1.trans hz.1) _))
        (hneg z ⟨hz.1,hz.2.trans hx.2⟩)
      rw [E,show pooledV q q=0 by simp [pooledV],sub_zero] at P
      by_contra! Z
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg Z.le (sub_nonneg.mpr gt.le))) P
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
    have CV : ContinuousAt (pooledV q) 1 := by
      unfold pooledV
      have C1 : ContinuousAt (fun z : ℝ => q*z) 1 := continuousAt_const.mul continuousAt_id
      have C2 : ContinuousAt (fun z : ℝ => A0 (q*z)) 1 := by
        have C0 : ContinuousAt A0 ((fun z : ℝ => q*z) 1) := by
          simpa using CA q hq.1.ne'
        exact C0.comp C1
      exact (C2.sub continuousAt_const).sub
        (continuousAt_const.mul ((CA 1 one_ne_zero).sub continuousAt_const))
    apply ge_of_tendsto (x := 𝓝[S] (1:ℝ)) CV.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
    exact interior z hz
  · exact interior x ⟨hx.1,hx'⟩

noncomputable def lawContrast {ι : Type*} [Fintype ι] (q m : ℝ) (w p : ι→ℝ) :=
  (∑ i,w i*p i*A0 (q*p i))-m*A0 (q*q)

theorem actual_law_contrast_bounds {ι : Type*} [Fintype ι] (q m : ℝ) (w p : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hp : ∀ i,p i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*p i=m)
    (hfit : (∑ i,w i*FranklV10MaskedConstants.bitEntropy (p i))=
       m*FranklV10MaskedConstants.bitEntropy q/q) :
    0≤lawContrast q m w p ∧ lawContrast q m w p≤m*(A0 (q*m)-A0 (q*q)) := by
  have R x : x*A0 x=FranklV10MaskedConstants.bitEntropy x := by
    unfold A0
    by_cases Z : x=0
    · simp [Z,FranklV10MaskedConstants.bitEntropy,FranklV10Coupling.entropyTerm]
    · field_simp
  have Rw (i : ι) : w i*p i*A0 (p i)=w i*FranklV10MaskedConstants.bitEntropy (p i) := by
    rw [mul_assoc,R]
  have F : ∑ i,w i*p i*A0 (p i)=m*A0 q := by
    simp_rw [Rw]
    simpa [A0,mul_div_assoc] using hfit
  have E (i : ι) : 0≤w i*p i*pooledV q (p i) := by
    rcases eq_or_lt_of_le (hp i).1 with zero | pos
    · rw [← zero]; simp
    · exact mul_nonneg (mul_nonneg (hw i) pos.le) (pooledV_nonneg q (p i) hq ⟨pos,(hp i).2⟩)
  have EN := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => E i)
  have I (i : ι) :
      w i*p i*pooledV q (p i)=w i*p i*A0 (q*p i)-A0 (q*q)*(w i*p i)-
      (L (q*q)/(q*L q))*(w i*p i*A0 (p i)-A0 q*(w i*p i)) := by unfold pooledV; ring
  have C : (∑ i,(w i*p i*A0 (p i)-A0 q*(w i*p i)))=0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hm,F]
    ring
  simp_rw [I,Finset.sum_sub_distrib,← Finset.mul_sum] at EN
  rw [C,hm,mul_zero,sub_zero] at EN
  refine ⟨by simpa [lawContrast,mul_comm (A0 (q*q)) m] using EN,?_⟩
  have bounds (i : ι) : q*p i∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hq.1.le (hp i).1,(mul_le_of_le_one_right hq.1.le (hp i).2).trans hq.2.le⟩
  have J := FranklV10MaskedBase.bit_entropy_concave.le_map_sum (t:=Finset.univ) (p:=fun i=>q*p i)
    (fun i _ => hw i) hw1 (fun i _ => bounds i)
  simp_rw [smul_eq_mul,show ∀ i,w i*(q*p i)=q*(w i*p i) by intro; ring,← Finset.mul_sum,hm] at J
  have H (x : ℝ) : x*A0 (q*x)=FranklV10MaskedConstants.bitEntropy (q*x)/q := by
    calc
      _ = ((q*x)*A0 (q*x))/q := by field_simp [hq.1.ne']; ring
      _ = _ := by rw [R]
  unfold lawContrast
  have eq (i : ι) : w i*p i*A0 (q*p i)=w i*FranklV10MaskedConstants.bitEntropy (q*p i)/q := by
    rw [mul_assoc,H]; ring
  rw [show m*(A0 (q*m)-A0 (q*q))=m*A0 (q*m)-m*A0 (q*q) by ring,H]
  apply sub_le_sub_right
  simp_rw [eq,div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right J (inv_nonneg.mpr hq.1.le)

end FranklV22YZEarlyHingeContrast
#print axioms FranklV22YZEarlyHingeContrast.actual_law_contrast_bounds
#print axioms FranklV22YZEarlyHingeContrast.actual_early_hinge_009
#print axioms FranklV22YZEarlyHingeContrast.actual_early_hinge_transport
#print axioms FranklV22YZEarlyHingeContrast.hinge_tangent_sharp_interior
#print axioms FranklV22YZEarlyHingeContrast.pooledV_pos_below
#print axioms FranklV22YZEarlyHingeContrast.V₁_deriv
#print axioms FranklV22YZEarlyHingeContrast.weighted_tangent_remainder_sign
#print axioms FranklV22YZEarlyHingeContrast.H_strictMonoOn
