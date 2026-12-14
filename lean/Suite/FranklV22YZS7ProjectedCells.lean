import Suite.FranklV22YZS7Ray80
namespace FranklV22YZS7Ray80
open Real Set Finset FranklV22YZS7Projection FranklV22YZExteriorGram FranklV22ShiftEntropyConcave
open FranklV22YZBreakpoints FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier FranklV22ShiftRatEntropy
private theorem anchorValid2 : valid t ∧ valid (t^2) ∧ 0<atmin := by decide +kernel
private theorem gram_cross_nonneg2 (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) : 0≤D x y := by
  rcases eq_or_lt_of_le hx.1 with H|H
  · rw [←H]; simp [D,h]
  rcases eq_or_lt_of_le hy.1 with K|K
  · rw [←K]; simp [D,h]
  have L : Filter.Tendsto (fun N => x*y*F x y N) Filter.atTop (nhds (D x y)) := by
    convert (gram_limit H hx.2 K hy.2).const_mul (x*y) using 1
    unfold D
    field_simp [H.ne',K.ne']
    ring
  apply ge_of_tendsto L
  apply Filter.Eventually.of_forall
  intro n
  unfold F
  apply mul_nonneg (mul_nonneg hx.1 hy.1)
  exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg
    (FranklV22ShiftEntropySeries.coef_nonneg i)
    (sub_nonneg.2 (pow_le_one₀ hx.1 hx.2))) (sub_nonneg.2 (pow_le_one₀ hy.1 hy.2)))
def prHi (l r : ℚ) : ℚ := r*Hhi t+t*hhi l r-hlo (l*t) (r*t)
def rdir1 (s : ℚ) := (1-s^2)/(1+s^2)
def rdir2 (s : ℚ) := 2*s/(1+s^2)
def projectedCell (a b c k z l r : ℚ) : Bool :=
  let X := makeCell l r
  let PL := max 0 (prLo l r)
  let PH := max 0 (prHi l r)
  let FD := r*X.nhi
  let PF := PH/sqrtL atmin
  let RS := max 0 (FD^2-PL^2/atmax)
  let RU := sqrtU RS
  let scale := sqrtL om
  let linear := min (z*l) (z*r)
  decide (X.Valid ∧ valid (l*t) ∧ valid (r*t) ∧
    0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤k ∧
    0<sqrtL atmin ∧ (sqrtL atmin)^2≤atmin ∧ 0≤RU ∧ RS≤RU^2 ∧
    0<scale ∧ scale^2≤om ∧ 0≤c*X.glo+k*hlo l r+linear ∧
    (min FD (a*PF+b*RU)≤scale*(c*X.glo+k*hlo l r+linear)))

theorem projectedCell_sound (a b c k z l r : ℚ) (H : projectedCell a b c k z l r=true)
    (ab : (a:ℝ)^2+(b:ℝ)^2=1) (x : ℝ) (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    (a:ℝ)*anchorProjection x (t:ℝ)+(b:ℝ)*orthogonalResidual x (t:ℝ) ≤
      sqrt (om:ℝ)*((c:ℝ)*g x+(k:ℝ)*h x+(z:ℝ)*x) := by
  obtain ⟨A,B,C,ha,hb,hc,hk,hsn,hs,hrn,hr,hcn,hsom,hRHS,hJ⟩ := of_decide_eq_true H
  have E := actual_cell_enclosure (makeCell l r) A x hx.1 hx.2
  have X : x∈Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr A.1).trans hx.1,hx.2.trans (by exact_mod_cast A.2.2.1)⟩
  have t0 : 0≤(t:ℝ) := by norm_num [t]
  have T : (t:ℝ)∈Icc (0:ℝ) 1 := by norm_num [t]
  have J := h_cert (l*t) (r*t) (x*(t:ℝ))
    (by push_cast; exact mul_nonneg (Rat.cast_nonneg.mpr A.1) t0)
    (by push_cast; exact mul_le_mul_of_nonneg_right hx.1 t0)
    (by push_cast; exact mul_le_mul_of_nonneg_right hx.2 t0)
    (by push_cast; exact (mul_le_mul_of_nonneg_right (show (r:ℝ)≤1 by exact_mod_cast A.2.2.1) t0).trans (by simpa using T.2)) B C
  have M : (prLo l r:ℝ) ≤ D x (t:ℝ) := by
    have Q := (bounded_h t anchorValid2.1).1
    have Y : 0≤h (t:ℝ) := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg T.1 T.2
    unfold prLo D
    push_cast
    have Q0 : 0≤(Hlo t:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : 0≤Hlo t)
    have e : (hlo l r:ℝ)≤h x := E.1.1
    linarith only [J.2,mul_le_mul hx.1 Q Q0 X.1,mul_le_mul_of_nonneg_left e t0]
  have P0 : 0≤D x (t:ℝ) := by
    exact gram_cross_nonneg2 x (t:ℝ) X T
  have P : (((max 0 (prLo l r)):ℚ):ℝ) ≤ D x (t:ℝ) := by
    push_cast; exact max_le P0 M
  have P' : 0≤(((max 0 (prLo l r)):ℚ):ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have DD : 0≤D x x := gram_cross_nonneg2 x x X X
  have Dcap := pow_le_pow_left₀ (show 0≤f x by rw [f_eq]; positivity) E.2.1.2 2
  rw [f_eq,sq_sqrt DD] at Dcap
  have R : (((max 0 (prLo l r)):ℚ):ℝ)^2/(atmax:ℝ) ≤ (anchorProjection x (t:ℝ))^2 := by
    rw [anchorProjection,div_pow,sq_sqrt anchor_pos.le]
    have M := pow_le_pow_left₀ P' P 2
    exact (div_le_div_of_nonneg_left (sq_nonneg _) anchor_pos anchor_bound.2).trans
      (div_le_div_of_nonneg_right M anchor_pos.le)
  have I : D x (t:ℝ) ≤ (prHi l r:ℝ) := by
    have U := (bounded_h t anchorValid2.1).2
    have U0 : 0≤(Hhi t:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : 0≤Hhi t)
    have e : h x≤(hhi l r:ℝ) := E.1.2
    unfold D prHi
    push_cast
    linarith only [J.1,mul_le_mul U hx.2 X.1 U0,mul_le_mul_of_nonneg_left e t0]
  have I' : D x (t:ℝ) ≤ (((max 0 (prHi l r)):ℚ):ℝ) :=
    I.trans (Rat.cast_le.mpr (le_max_right _ _))
  have C0 : 0<((sqrtL atmin:ℚ):ℝ) := Rat.cast_pos.mpr hsn
  have C1 : ((sqrtL atmin:ℚ):ℝ)≤sqrt (D (t:ℝ) (t:ℝ)) := by
    apply le_sqrt_of_sq_le
    exact (by exact_mod_cast hs : ((sqrtL atmin:ℚ):ℝ)^2≤(atmin:ℝ)).trans anchor_bound.1
  have PHi : anchorProjection x (t:ℝ) ≤
      ((((max 0 (prHi l r))/sqrtL atmin):ℚ):ℝ) := by
    unfold anchorProjection
    push_cast at I' ⊢
    exact (div_le_div_of_nonneg_right I' (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (le_max_left (0:ℝ) (prHi l r:ℝ)) C0 C1)
  let S : ℚ := max 0 ((r*(makeCell l r).nhi)^2-(max 0 (prLo l r))^2/atmax)
  have RS : D x x-(anchorProjection x (t:ℝ))^2≤(S:ℝ) := by
    apply le_trans _ (Rat.cast_le.mpr (le_max_right _ _))
    push_cast at Dcap R ⊢
    change D x x ≤ ((r:ℝ)*(makeCell l r).nhi)^2 at Dcap
    linarith only [Dcap,R]
  have RHi : orthogonalResidual x (t:ℝ) ≤ (sqrtU S:ℝ) := by
    unfold orthogonalResidual
    exact (sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hrn, RS.trans (by exact_mod_cast hr : (S:ℝ)≤(sqrtU S:ℝ)^2)⟩)
  have θa : 0≤(a:ℝ) := Rat.cast_nonneg.mpr ha
  have θb : 0≤(b:ℝ) := Rat.cast_nonneg.mpr hb
  have Hproj := add_le_add (mul_le_mul_of_nonneg_left PHi θa) (mul_le_mul_of_nonneg_left RHi θb)
  have Pyth : anchorProjection x (t:ℝ)^2+orthogonalResidual x (t:ℝ)^2=D x x := by
    have V := residual_quadratic x x (t:ℝ) X X T anchor_pos 1 0
    have W : 0≤D x x-(anchorProjection x (t:ℝ))^2 := by
      unfold anchorProjection
      rw [div_pow,sq_sqrt anchor_pos.le]
      simpa using V
    unfold orthogonalResidual
    rw [sq_sqrt W]
    ring
  have Hdiag : (a:ℝ)*anchorProjection x (t:ℝ)+(b:ℝ)*orthogonalResidual x (t:ℝ) ≤ f x := by
    rw [f_eq]
    apply le_sqrt_of_sq_le
    have Q := sq_nonneg ((b:ℝ)*anchorProjection x (t:ℝ)-(a:ℝ)*orthogonalResidual x (t:ℝ))
    linear_combination Q + (anchorProjection x (t:ℝ)^2+orthogonalResidual x (t:ℝ)^2)*ab+Pyth
  have MM := le_min (Hdiag.trans E.2.1.2) Hproj
  have MC := (Rat.cast_le (K:=ℝ)).mpr hJ
  push_cast at MC MM
  change _≤min ((r:ℝ)*(makeCell l r).nhi) _ at MM
  have SC : (sqrtL om:ℝ)≤sqrt (om:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hsom)
  let ALo : ℚ := c*(makeCell l r).glo+k*hlo l r+min (z*l) (z*r)
  have N0 : 0≤(ALo:ℝ) := Rat.cast_nonneg.mpr hRHS
  have W : ((min (z*l) (z*r):ℚ):ℝ)≤(z:ℝ)*x := by
    push_cast
    rcases le_or_gt 0 (z:ℝ) with Z|Z
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 Z)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 Z.le)
  have BL : (ALo:ℝ)≤(c:ℝ)*g x+(k:ℝ)*h x+(z:ℝ)*x := by
    unfold ALo
    push_cast at W ⊢
    have Q : (hlo l r:ℝ)≤h x := E.1.1
    linarith only [W,mul_le_mul_of_nonneg_left E.2.2.1.1 (Rat.cast_nonneg.mpr hc),
      mul_le_mul_of_nonneg_left Q (Rat.cast_nonneg.mpr hk)]
  unfold ALo at BL N0
  push_cast at BL N0
  exact (MM.trans MC).trans (mul_le_mul SC BL N0 (sqrt_nonneg _))
#print axioms projectedCell_sound
end FranklV22YZS7Ray80
