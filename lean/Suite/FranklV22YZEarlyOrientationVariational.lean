import Suite.FranklV22YZEarlyCountCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
namespace FranklV22YZEarlyOrientationVariational
open Real Set

private theorem rolle {f d : ℝ→ℝ} {l r : ℝ} (lr : l<r) (he : f l=f r)
    (D : ∀ x∈Icc l r, HasDerivAt f (d x) x) :
    ∃ x∈Ioo l r, d x=0 := by
  have C : ContinuousOn f (Icc l r) := fun x hx => (D x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_zero lr C he
    (fun x hx=>D x ⟨hx.1.le,hx.2.le⟩)
  exact ⟨x,hx,H⟩

private theorem three_zero_rolle {f d₁ d₂ : ℝ→ℝ} {a b c : ℝ}
    (ab : a<b) (bc : b<c) (fa : f a=0) (fb : f b=0) (fc : f c=0)
    (F : ∀ x∈Icc a c,HasDerivAt f (d₁ x) x)
    (D : ∀ x∈Icc a c,HasDerivAt d₁ (d₂ x) x) :
    ∃ x∈Ioo a c,d₂ x=0 := by
  obtain ⟨x,hx,X⟩ := rolle ab (fa.trans fb.symm) (fun t ht=>F t ⟨ht.1,ht.2.trans bc.le⟩)
  obtain ⟨y,hy,Y⟩ := rolle bc (fb.trans fc.symm) (fun t ht=>F t ⟨ab.le.trans ht.1,ht.2⟩)
  obtain ⟨z,hz,Z⟩ := rolle (hx.2.trans hy.1) (X.trans Y.symm)
    (fun t ht=>D t ⟨hx.1.le.trans ht.1,ht.2.trans hy.2.le⟩)
  exact ⟨z,⟨hx.1.trans hz.1,hz.2.trans hy.2⟩,Z⟩

private theorem triple_Rolle_repeated {f d₁ d₂ d₃ : ℝ→ℝ} {b x R : ℝ}
    (hb : b∈Ioc (0:ℝ) R) (hx : x∈Ioc (0:ℝ) R) (hne : x≠b)
    (f0 : f 0=0) (fb : f b=0) (fx : f x=0) (db : d₁ b=0)
    (F : ∀ z∈Icc (0:ℝ) R,HasDerivAt f (d₁ z) z)
    (D : ∀ z∈Icc (0:ℝ) R,HasDerivAt d₁ (d₂ z) z)
    (E : ∀ z∈Icc (0:ℝ) R,HasDerivAt d₂ (d₃ z) z) :
    ∃ z∈Ioo (0:ℝ) R,d₃ z=0 := by
  rcases lt_or_gt_of_ne hne with A|A
  · obtain ⟨p,hp,P⟩ := rolle hx.1 (f0.trans fx.symm) (fun y hy=>F y ⟨hy.1,hy.2.trans hx.2⟩)
    obtain ⟨r,hr,U⟩ := rolle A (fx.trans fb.symm)
      (fun y hy=>F y ⟨hx.1.le.trans hy.1,hy.2.trans hb.2⟩)
    obtain ⟨z,hz,Z⟩ := three_zero_rolle (hp.2.trans hr.1) hr.2 P U db
      (fun y hy=>D y ⟨hp.1.le.trans hy.1,hy.2.trans hb.2⟩)
      (fun y hy=>E y ⟨hp.1.le.trans hy.1,hy.2.trans hb.2⟩)
    exact ⟨z,⟨hp.1.trans hz.1,hz.2.trans_le hb.2⟩,Z⟩
  · obtain ⟨p,hp,P⟩ := rolle hb.1 (f0.trans fb.symm) (fun y hy=>F y ⟨hy.1,hy.2.trans hb.2⟩)
    obtain ⟨r,hr,U⟩ := rolle A (fb.trans fx.symm)
      (fun y hy=>F y ⟨hb.1.le.trans hy.1,hy.2.trans hx.2⟩)
    obtain ⟨z,hz,Z⟩ := three_zero_rolle hp.2 hr.1 P db U
      (fun y hy=>D y ⟨hp.1.le.trans hy.1,hy.2.trans (hr.2.le.trans hx.2)⟩)
      (fun y hy=>E y ⟨hp.1.le.trans hy.1,hy.2.trans (hr.2.le.trans hx.2)⟩)
    exact ⟨z,⟨hp.1.trans hz.1,hz.2.trans (hr.2.trans_le hx.2)⟩,Z⟩

noncomputable def hermiteQuad (f df : ℝ→ℝ) (b x : ℝ) :=
  f b + df b*(x-b) + ((f 0-f b+b*df b)/b^2)*(x-b)^2

theorem orientation_hermite_majorant
    {f d₁ d₂ d₃ : ℝ→ℝ} {b x R : ℝ}
    (hb : b∈Ioc (0:ℝ) R) (hx : x∈Icc (0:ℝ) R)
    (F : ∀ z∈Icc (0:ℝ) R,HasDerivAt f (d₁ z) z)
    (D : ∀ z∈Icc (0:ℝ) R,HasDerivAt d₁ (d₂ z) z)
    (E : ∀ z∈Icc (0:ℝ) R,HasDerivAt d₂ (d₃ z) z)
    (sign : ∀ z∈Ioo (0:ℝ) R,d₃ z≤0) :
    f x≤hermiteQuad f d₁ b x := by
  let c := (f 0-f b+b*d₁ b)/b^2
  have P0 : hermiteQuad f d₁ b 0=f 0 := by
    unfold hermiteQuad
    field_simp [hb.1.ne']
    ring
  have Pb : hermiteQuad f d₁ b b=f b := by simp [hermiteQuad]
  by_cases x0 : x=0
  · simp [x0,P0]
  by_cases xb : x=b
  · simp [xb,Pb]
  have xp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm x0)
  let k := (f x-hermiteQuad f d₁ b x)/(x*(x-b)^2)
  let g : ℝ→ℝ := fun z=>f z-hermiteQuad f d₁ b z-k*z*(z-b)^2
  let g₁ : ℝ→ℝ := fun z=>d₁ z-(d₁ b+2*c*(z-b))-k*((z-b)^2+2*z*(z-b))
  let g₂ : ℝ→ℝ := fun z=>d₂ z-2*c-k*(6*z-4*b)
  let g₃ : ℝ→ℝ := fun z=>d₃ z-6*k
  have poly (z : ℝ) : HasDerivAt (hermiteQuad f d₁ b) (d₁ b+2*c*(z-b)) z := by
    let Z := (hasDerivAt_id z).sub_const b
    convert (((hasDerivAt_const z (f b)).add (Z.const_mul (d₁ b))).add
      ((Z.pow 2).const_mul c)) using 1
    simp <;> ring
  have G (z : ℝ) (hz : z∈Icc (0:ℝ) R) : HasDerivAt g (g₁ z) z := by
    let Z := (hasDerivAt_id z).sub_const b
    convert ((F z hz).sub (poly z)).sub (((((hasDerivAt_id z).const_mul k)).mul (Z.pow 2))) using 1
    simp [g₁,Z] <;> ring
  have G₁ (z : ℝ) (hz : z∈Icc (0:ℝ) R) : HasDerivAt g₁ (g₂ z) z := by
    let Z := (hasDerivAt_id z).sub_const b
    convert ((D z hz).sub ((hasDerivAt_const z (d₁ b)).add (Z.const_mul (2*c)))).sub
      (((Z.pow 2).add (((hasDerivAt_id z).const_mul 2).mul Z)).const_mul k) using 1
    simp [g₂,Z] <;> ring_nf <;> simp
  have G₂ (z : ℝ) (hz : z∈Icc (0:ℝ) R) : HasDerivAt g₂ (g₃ z) z := by
    convert ((E z hz).sub (hasDerivAt_const z (2*c))).sub
      ((((hasDerivAt_id z).const_mul 6).sub_const (4*b)).const_mul k) using 1
    simp [g₃] <;> ring
  have X : x*(x-b)^2≠0 := mul_ne_zero xp.ne' (pow_ne_zero 2 (sub_ne_zero.mpr xb))
  have gx : g x=0 := by
    dsimp [g,k]
    field_simp [X,xp.ne',sub_ne_zero.mpr xb]
    ring
  obtain ⟨z,hz,Z⟩ := triple_Rolle_repeated hb ⟨xp,hx.2⟩ xb
    (by simp [g,P0]) (by simp [g,Pb]) gx (by simp [g₁]) G G₁ G₂
  have kn : k≤0 := by
    dsimp [g₃] at Z
    linarith [sign z hz]
  have H := mul_nonpos_of_nonpos_of_nonneg kn (mul_nonneg xp.le (sq_nonneg (x-b)))
  dsimp [k] at H
  rw [div_mul_cancel₀ _ X] at H
  exact sub_nonpos.mp H

noncomputable def expAtom (τ d x : ℝ) := τ*exp (-d*x)
noncomputable def partBase (τ d x : ℝ) := 1-τ+expAtom τ d x
noncomputable def part (τ d x : ℝ) := log (partBase τ d x)
noncomputable def tilted (τ d x : ℝ) := expAtom τ d x/partBase τ d x

private theorem expAtom_pos {τ d x : ℝ} (hτ : 0<τ) : 0<expAtom τ d x :=
  mul_pos hτ (exp_pos _)

private theorem base_pos {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) : 0<partBase τ d x :=
  add_pos (sub_pos.mpr hτ.2) (expAtom_pos hτ.1)

theorem tilted_interior {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    tilted τ d x∈Ioo (0:ℝ) 1 := by
  unfold tilted
  exact ⟨div_pos (expAtom_pos hτ.1) (base_pos hτ),
    (div_lt_one (base_pos hτ)).2 (by unfold partBase; linarith [hτ.2])⟩

theorem tilted_le_anchor {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) (hd : 0≤d) (hx : 0≤x) :
    tilted τ d x≤τ := by
  unfold tilted
  apply (div_le_iff₀ (base_pos hτ)).2
  have A : expAtom τ d x≤τ := by
    unfold expAtom
    exact mul_le_of_le_one_right hτ.1.le ((exp_le_one_iff).2 (by nlinarith [mul_nonneg hd hx]))
  unfold partBase
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2.le) (sub_nonneg.mpr A)]

private theorem expAtom_deriv (τ d x : ℝ) :
    HasDerivAt (expAtom τ d) (-d*expAtom τ d x) x := by
  have E := ((hasDerivAt_id x).const_mul (-d)).exp.const_mul τ
  convert E using 1
  simp only [expAtom,id_eq,mul_one]
  ring

theorem part_deriv {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    HasDerivAt (part τ d) (-d*tilted τ d x) x := by
  have B := (hasDerivAt_const x (1-τ)).add (expAtom_deriv τ d x)
  convert B.log (base_pos hτ).ne' using 1
  unfold tilted partBase
  simp only [zero_add,mul_div_assoc]

theorem tilted_deriv {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    HasDerivAt (tilted τ d) (-d*tilted τ d x*(1-tilted τ d x)) x := by
  have B := (hasDerivAt_const x (1-τ)).add (expAtom_deriv τ d x)
  convert (expAtom_deriv τ d x).div B (base_pos hτ).ne' using 1
  simp only [zero_add]
  change -d*(expAtom τ d x/partBase τ d x)*(1-expAtom τ d x/partBase τ d x) =
    ((-d*expAtom τ d x)*partBase τ d x-expAtom τ d x*(-d*expAtom τ d x))/(partBase τ d x)^2
  field_simp [(base_pos hτ).ne']
  <;> ring

theorem part_second {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun z=> -d*tilted τ d z) (d^2*tilted τ d x*(1-tilted τ d x)) x := by
  convert (tilted_deriv (d:=d) (x:=x) hτ).const_mul (-d) using 1
  ring

theorem part_third {τ d x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun z=> d^2*tilted τ d z*(1-tilted τ d z))
      (-d^3*tilted τ d x*(1-tilted τ d x)*(1-2*tilted τ d x)) x := by
  have T := tilted_deriv (d:=d) (x:=x) hτ
  convert (T.const_mul (d^2)).mul ((hasDerivAt_const x (1:ℝ)).sub T) using 1
  ring

private theorem part_anchor (τ d : ℝ) : part τ d 0=0 := by
  unfold part partBase expAtom
  simp

theorem part_bregman_exact {τ d b : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    part τ d 0-part τ d b+b*(-d*tilted τ d b)=
      FranklV22YZEarlyCountCurvature.KL (tilted τ d b) τ := by
  have E : 0<expAtom τ d b := expAtom_pos hτ.1
  have Z : 0<partBase τ d b := base_pos hτ
  have C : 1-tilted τ d b=(1-τ)/partBase τ d b := by
    unfold tilted
    field_simp [Z.ne']
    unfold partBase
    ring
  have A : log (tilted τ d b)-log τ=-d*b-part τ d b := by
    unfold tilted part
    rw [log_div E.ne' Z.ne']
    unfold expAtom
    rw [log_mul hτ.1.ne' (exp_pos _).ne',log_exp]
    ring
  have B : log (1-tilted τ d b)-log (1-τ)=-part τ d b := by
    rw [C,log_div (sub_pos.mpr hτ.2).ne' Z.ne']
    unfold part
    ring
  unfold FranklV22YZEarlyCountCurvature.KL
  rw [A,B,part_anchor]
  ring

theorem actual_orientation_partition_upper (τ d b x : ℝ) (hτ : τ∈Ioc (0:ℝ) (1/2))
    (hd : 0≤d) (hb : b∈Ioc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    part τ d x ≤ part τ d b-d*tilted τ d b*(x-b)+
        (FranklV22YZEarlyCountCurvature.KL (tilted τ d b) τ/b^2)*(x-b)^2 := by
  have t : τ∈Ioo (0:ℝ) 1 := ⟨hτ.1,by linarith [hτ.2]⟩
  have S (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
      -d^3*tilted τ d z*(1-tilted τ d z)*(1-2*tilted τ d z)≤0 := by
    have T := tilted_interior (d:=d) (x:=z) t
    have C := tilted_le_anchor t hd hz.1.le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hd _)) T.1.le)
        (sub_nonneg.mpr T.2.le))
      (by linarith [C,hτ.2])
  have Q := orientation_hermite_majorant hb hx
    (fun z _=>part_deriv (d:=d) (x:=z) t)
    (fun z _=>part_second (d:=d) (x:=z) t)
    (fun z _=>part_third (d:=d) (x:=z) t) S
  unfold hermiteQuad at Q
  rw [part_bregman_exact t] at Q
  convert Q using 1 <;> ring


noncomputable def actualT0 (q m : ℝ) := 1-2*m/(1+m/q)
noncomputable def actualT1 (q : ℝ) := (1-q)/(1+q)
noncomputable def actualShift (q m : ℝ) := 2+(q-m)/(m*(1-q))
noncomputable def actualD (q m : ℝ) := log (actualShift q m)/(q*q)

theorem actualT0_range (q m : ℝ) (hm : 0.6112≤m) (hmq : m≤q) (hq : q<1) :
    actualT0 q m∈Ioc (0:ℝ) (1/2) := by
  have m0 : 0<m := by linarith
  have q0 : 0<q := m0.trans_le hmq
  have R : m≤m/q := by
    exact (le_div_iff₀ q0).2 (mul_le_of_le_one_right m0.le hq.le)
  have R1 : m/q≤1 := (div_le_iff₀ q0).2 (by simpa using hmq)
  have H : 0<1+m/q := by linarith
  have G : 2*m/(1+m/q)<1 := (div_lt_iff₀ H).2 (by linarith)
  have E : m≤2*m/(1+m/q) := (le_div_iff₀ H).2 (by nlinarith [mul_le_mul_of_nonneg_left R1 m0.le])
  exact ⟨sub_pos.mpr G,by unfold actualT0; linarith⟩

theorem actual_shift_ge_two (q m : ℝ) (hm : 0<m) (hmq : m≤q) (hq : q<1) :
    2≤actualShift q m := by
  unfold actualShift
  linarith [div_nonneg (sub_nonneg.mpr hmq) (mul_nonneg hm.le (sub_nonneg.mpr hq.le))]

theorem actualD_nonneg (q m : ℝ) (hm : 0<m) (hmq : m≤q) (hq : q<1) : 0≤actualD q m := by
  unfold actualD
  exact div_nonneg (log_nonneg ((by norm_num : (1:ℝ)≤2).trans (actual_shift_ge_two q m hm hmq hq)))
    (by nlinarith)

theorem original_tilted_at_sq (q m : ℝ) (hm : 0.6112≤m) (hmq : m≤q) (hq : q<1) :
    tilted (actualT0 q m) (actualD q m) (q*q)=actualT1 q := by
  have m0 : 0<m := by linarith
  have q0 : 0<q := m0.trans_le hmq
  have t := actualT0_range q m hm hmq hq
  have A : 0<actualShift q m := (by norm_num : (0:ℝ)<2).trans_le (actual_shift_ge_two q m m0 hmq hq)
  have E : exp (-actualD q m*(q*q)) = 1/actualShift q m := by
    unfold actualD
    rw [show -(log (actualShift q m)/(q*q))*(q*q)= -log (actualShift q m) by
      field_simp [q0.ne']]
    rw [exp_neg,exp_log A,one_div]
  have Hτ : actualT0 q m∈Ioo (0:ℝ) 1 := ⟨t.1,by linarith [t.2]⟩
  unfold tilted
  apply (div_eq_iff (base_pos (d:=actualD q m) (x:=q*q) Hτ).ne').2
  unfold partBase expAtom
  rw [E]
  have U : 0<1+m/q := by positivity
  have B : 1+q≠0 := by linarith
  have C : 1-q≠0 := (sub_pos.mpr hq).ne'
  unfold actualT0 actualT1
  field_simp [A.ne',U.ne',B]
  unfold actualShift
  field_simp [m0.ne',q0.ne',C,mul_ne_zero m0.ne' C]
  <;> ring

theorem original_lower_orientation_Hermite (q m x : ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q<1) (hx : x∈Icc (0:ℝ) 1) :
    let τ := actualT0 q m
    let d := actualD q m
    let b := q*q
    part τ d x ≤ part τ d b-d*actualT1 q*(x-b)+
      FranklV22YZEarlyCountCurvature.KL (actualT1 q) τ/b^2*(x-b)^2 := by
  have m0 : 0<m := by linarith
  have q0 : 0<q := m0.trans_le hmq
  have hb : q*q∈Ioc (0:ℝ) 1 := ⟨mul_pos q0 q0,by nlinarith [mul_pos q0 (sub_pos.mpr hq)]⟩
  have T := actual_orientation_partition_upper (actualT0 q m) (actualD q m) (q*q) x
    (actualT0_range q m hm hmq hq) (actualD_nonneg q m m0 hmq hq) hb hx
  rw [original_tilted_at_sq q m hm hmq hq] at T
  exact T


open FranklV22YZEarlyCountCurvature (KL)

noncomputable def ell (τ ρ : ℝ) := log (1-τ)-log (1-ρ)
noncomputable def logOddsShift (τ ρ d x : ℝ) : ℝ :=
  (log τ-log ρ)-ell τ ρ-d*x
noncomputable def quadraticCoef (τ d b : ℝ) :=
  KL (tilted τ d b) τ/b^2
noncomputable def linearCoef (τ ρ d b : ℝ) :=
  d*(ρ-tilted τ d b)-2*b*quadraticCoef τ d b
noncomputable def polyC (τ ρ d b x : ℝ) :=
  hermiteQuad (part τ d) (fun z=> -d*tilted τ d z) b x-
    ρ*logOddsShift τ ρ d x-ell τ ρ

theorem kl_matches_Bernoulli (s u : ℝ) :
    KL u s = FranklV10MaskedKLDefect.bernKL s u := by
  unfold KL FranklV10MaskedKLDefect.bernKL FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
  ring

theorem KL_nonneg_exact {s u : ℝ} (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    0≤KL u s := by
  rw [kl_matches_Bernoulli]
  exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans
    (FranklV22ThreeCopyBinaryPinsker.binary_pinsker hs.1 hs.2 hu.1 hu.2)

theorem exact_legendre_parameter (τ ρ d x t : ℝ) (hτ : τ∈Ioo (0:ℝ) 1) :
    KL t ρ-KL t (tilted τ d x)=t*logOddsShift τ ρ d x +ell τ ρ - part τ d x := by
  have E : 0<expAtom τ d x := expAtom_pos hτ.1
  have Z : 0<partBase τ d x := base_pos hτ
  have C : 1-tilted τ d x=(1-τ)/partBase τ d x := by
    unfold tilted
    field_simp [Z.ne']
    unfold partBase
    ring
  have A : log (tilted τ d x)=log τ-d*x-part τ d x := by
    unfold tilted part
    rw [log_div E.ne' Z.ne']
    unfold expAtom
    rw [log_mul hτ.1.ne' (exp_pos _).ne',log_exp]
    ring
  have B : log (1-tilted τ d x)=log (1-τ)-part τ d x := by
    rw [C,log_div (sub_pos.mpr hτ.2).ne' Z.ne']
    rfl
  unfold KL logOddsShift ell
  rw [A,B]
  ring

theorem original_fitted_tilt_polynomial_lower
    (τ ρ d b x t : ℝ) (hτ : τ∈Ioc (0:ℝ) (1/2)) (hd : 0≤d)
    (hb : b∈Ioc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    (1-x)*((t-ρ)*logOddsShift τ ρ d x-polyC τ ρ d b x) ≤ (1-x)*KL t ρ := by
  have τI : τ∈Ioo (0:ℝ) 1 := ⟨hτ.1,by linarith [hτ.2]⟩
  have T := KL_nonneg_exact (tilted_interior (d:=d) (x:=x) τI) ht
  have P := orientation_hermite_majorant hb hx
    (fun z _=>part_deriv (d:=d) (x:=z) τI)
    (fun z _=>part_second (d:=d) (x:=z) τI)
    (fun z _=>part_third (d:=d) (x:=z) τI) (by
      intro z hz
      have U := tilted_interior (d:=d) (x:=z) τI
      have V := tilted_le_anchor τI hd hz.1.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hd _)) U.1.le)
          (sub_nonneg.mpr U.2.le)) (by linarith [V,hτ.2]))
  have Q := exact_legendre_parameter τ ρ d x t τI
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.2)
  unfold polyC
  linarith only [P,Q,T,show (t-ρ)*logOddsShift τ ρ d x=
      t*logOddsShift τ ρ d x-ρ*logOddsShift τ ρ d x by ring]

noncomputable def rollingCost (Q J C p : ℝ) : ℝ :=
  (1-p)*(Q*p^2+J*p+C)
noncomputable def rollingSlope (Q J C p : ℝ) : ℝ :=
  -3*Q*p^2+2*(Q-J)*p+J-C

theorem rolling_curvature_exact (Q J C x y : ℝ) (hQ : 0≤Q)
    (hx : x≤1) (hy : y≤1) :
    -(2*Q+J)*(x-y)^2 ≤
      rollingCost Q J C x-rollingCost Q J C y-rollingSlope Q J C y*(x-y) := by
  have E : 0≤Q*(3-x-2*y)*(x-y)^2 :=
    mul_nonneg (mul_nonneg hQ (by linarith)) (sq_nonneg _)
  unfold rollingCost rollingSlope
  linear_combination E

theorem young_exact_orientation_coefficient (rem k p z : ℝ) (hr : 0<rem) :
    -(k^2/(8*rem))*z^2 ≤ 2*rem*p^2+k*p*z := by
  have G := div_nonneg (sq_nonneg (2*rem*p+k*z/2)) (show 0≤2*rem by linarith)
  have I : (2*rem*p+k*z/2)^2/(2*rem) =
      2*rem*p^2+k*p*z+(k^2/(8*rem))*z^2 := by
    field_simp [hr.ne']
    ring
  rw [I] at G
  linarith

open scoped BigOperators

theorem actual_orientation_variance_charge {ι : Type*} [Fintype ι]
    (rem k : ℝ) (p z w : ι→ℝ) (hr : 0<rem) (hw : ∀ i,0≤w i) :
    -(k^2/(8*rem))*(∑ i,w i*(z i)^2) ≤
      2*rem*(∑ i,w i*(p i)^2)+k*(∑ i,w i*(p i)*(z i)) := by
  have R := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (young_exact_orientation_coefficient rem k (p i) (z i) hr) (hw i)
  have L (i : ι) :
      w i*(-(k^2/(8*rem))*(z i)^2)=-(k^2/(8*rem))*(w i*(z i)^2) := by ring
  have H (i : ι) :
      w i*(2*rem*(p i)^2+k*(p i)*(z i))=2*rem*(w i*(p i)^2)+k*(w i*(p i)*(z i)) := by ring
  simp_rw [L,H,Finset.sum_add_distrib,←Finset.mul_sum] at R
  exact R

end FranklV22YZEarlyOrientationVariational
#print axioms FranklV22YZEarlyOrientationVariational.actual_orientation_variance_charge
#print axioms FranklV22YZEarlyOrientationVariational.original_fitted_tilt_polynomial_lower
#print axioms FranklV22YZEarlyOrientationVariational.original_lower_orientation_Hermite
#print axioms FranklV22YZEarlyOrientationVariational.actual_orientation_partition_upper
#print axioms FranklV22YZEarlyOrientationVariational.orientation_hermite_majorant
