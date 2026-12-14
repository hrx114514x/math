import Suite.FranklV22YZAffineUpperSquare
namespace FranklV22YZDiagonalOneDimensional
open Real Set FranklV22YZEndpointSharpActual FranklV22YZEndpointCompact
open FranklV22YZExteriorGram FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZClosedRateCell

theorem bilinear_of_two_quadratic_supports (A B C D R : ℝ)
    (X : A^2-0.2518*B^2+2*0.2518*(B-R)^2≤0.1898)
    (Y : C^2-0.2518*D^2+2*0.2518*(D-R)^2≤0.1898) :
    A*C-0.2518*B*D≤0.1898 := by
  nlinarith only [X,Y,sq_nonneg (A-C),sq_nonneg (B+D-2*R)]

noncomputable def rx (x : ℝ) := sqrt ((1-x)*h x)
noncomputable def diagSite (x : ℝ) :=
  (f x/g x)^2-0.2518*(rx x/g x)^2+2*0.2518*(rx x/g x-0.324)^2

private theorem Hnonneg (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0≤h x := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  exact binEntropy_nonneg hx.1 hx.2

theorem V_ge_rx_prod (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    2*rx x*rx y≤V x y := by
  have X := sub_nonneg.mpr hx.2
  have Y := sub_nonneg.mpr hy.2
  have Hx := Hnonneg x hx
  have Hy := Hnonneg y hy
  let A:ℝ := (1-y)*h x
  let B:ℝ := (1-x)*h y
  have A0 : 0≤A := mul_nonneg Y Hx
  have B0 : 0≤B := mul_nonneg X Hy
  have R : sqrt A*sqrt B=rx x*rx y := by
    unfold rx
    rw [←sqrt_mul A0,←sqrt_mul (mul_nonneg X Hx)]
    congr 1
    dsimp [A,B]
    ring
  unfold V
  change 2*rx x*rx y≤A+B
  nlinarith only [R,sq_nonneg (sqrt A-sqrt B),sq_sqrt A0,sq_sqrt B0]

theorem diagonal_support_sharp_affine (x y : ℝ)
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (hpp : 1/2≤x*y) (gX : 0<g x) (gY : 0<g y)
    (X : diagSite x≤0.1898) (Y : diagSite y≤0.1898) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  unfold diagSite at X Y
  have H := bilinear_of_two_quadratic_supports _ _ _ _ _ X Y
  have Q := mul_le_mul_of_nonneg_right H (mul_nonneg gX.le gY.le)
  have F : (f x/g x)*(f y/g y)*(g x*g y)=f x*f y := by field_simp
  have G : 0.2518*(rx x/g x)*(rx y/g y)*(g x*g y)=0.2518*rx x*rx y := by field_simp
  rw [sub_mul,F,G] at Q
  have hBB := sharp2_dominates_literal_BB x y hx hy
  rw [switchCost,if_neg (not_lt.mpr hpp),sub_zero] at hBB
  have hV := (V_ge_rx_prod x y ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩).trans
    ((le_max_right 0 _).trans hBB)
  have GD := exterior_gram hx.1.le hx.2.le hy.1.le hy.2.le
  rw [←f_eq,←f_eq] at GD
  linarith only [Q,hV,GD]
#print axioms diagonal_support_sharp_affine

open Filter Topology FranklV22ShiftEntropySeries
private theorem Ddiag_nonneg (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : 0≤D x x := by
  have H : Tendsto (fun N=>x*x*FranklV22YZExteriorGram.F x x N) atTop (𝓝 (D x x)) := by
    convert (gram_limit hx.1 hx.2.le hx.1 hx.2.le).const_mul (x*x) using 1
    unfold D
    field_simp [hx.1.ne']
    ring
  apply ge_of_tendsto H
  apply Eventually.of_forall
  intro n
  have P : 0≤FranklV22YZExteriorGram.F x x n := by
    unfold FranklV22YZExteriorGram.F
    apply Finset.sum_nonneg
    intro i _
    simpa only [mul_assoc] using mul_nonneg (coef_nonneg i) (mul_self_nonneg (1-x^(i-1)))
  exact mul_nonneg (mul_nonneg hx.1.le hx.1.le) P

theorem diagSite_of_raw (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) (gX : 0<g x)
    (X : D x x+0.2518*((1-x)*h x)
      +2*0.2518*0.324^2*h (x^2)-4*0.2518*0.324*(rx x*g x)≤0.1898*h (x^2)) :
    diagSite x≤0.1898 := by
  have hxx : x^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith only [sq_nonneg (x-1),mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le),hx.2]⟩
  have S : (g x)^2=h (x^2) := sq_sqrt (Hnonneg (x^2) hxx)
  have R : (rx x)^2=(1-x)*h x := sq_sqrt (mul_nonneg
    (sub_nonneg.mpr hx.2.le) (Hnonneg x ⟨hx.1.le,hx.2.le⟩))
  have T : (f x)^2=D x x := by rw [f_eq,sq_sqrt (Ddiag_nonneg x hx)]
  have K : diagSite x*(g x)^2 = (f x)^2 + 0.2518*(rx x)^2
      +2*0.2518*0.324^2*(g x)^2-4*0.2518*0.324*(rx x*g x) := by
    unfold diagSite
    field_simp [gX.ne']
    ring
  rw [T,R,S] at K
  have B : diagSite x*(g x)^2≤0.1898*(g x)^2 := by rw [S,K]; exact X
  exact le_of_mul_le_mul_right B (sq_pos_of_pos gX)
#print axioms diagSite_of_raw

open FranklV22YZAdaptiveSecondTier FranklV22ShiftRatEntropy

def diagCert (l r : ℚ) : Bool :=
  let C := makeCell l r
  decide (C.Valid ∧ 0<l ∧ r<1 ∧ 0<C.glo ∧
    2*r*hhi l r - hlo (l^2) (r^2)
      +0.2518*((1-l)*hhi l r)
      +2*0.2518*0.324^2*hhi (l^2) (r^2)-4*0.2518*0.324*(C.zlo*C.glo)
      ≤0.1898*hlo (l^2) (r^2))

theorem diagCert_sound (l r : ℚ) (C : diagCert l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : 0<g x ∧ diagSite x≤0.1898 := by
  let T := makeCell l r
  obtain ⟨hT,hL,hR,hG,hI⟩ := of_decide_eq_true C
  change T.Valid at hT
  have xl : 0<(l:ℝ) := Rat.cast_pos.mpr hL
  have xr : (r:ℝ)<1 := by exact_mod_cast hR
  have XI : x∈Ioo (0:ℝ) 1 := ⟨xl.trans_le hx.1,hx.2.trans_lt xr⟩
  have A := actual_cell_enclosure T hT x hx.1 hx.2
  have B := h_cert (l^2) (r^2) (x^2) (by push_cast; positivity)
    (by push_cast; exact pow_le_pow_left₀ xl.le hx.1 2)
    (by push_cast; exact pow_le_pow_left₀ XI.1.le hx.2 2)
    (by push_cast; simpa using pow_le_pow_left₀ (XI.1.le.trans hx.2) xr.le 2)
    hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  have G : 0<g x := (Rat.cast_pos.mpr hG).trans_le A.2.2.1.1
  have H : 0≤h x := Hnonneg _ ⟨XI.1.le,XI.2.le⟩
  have D₀ := mul_le_mul hx.2 A.1.2 H (XI.1.le.trans hx.2)
  have R₀ := mul_le_mul (sub_le_sub_left hx.1 1) A.1.2 H (by linarith only [hx.1,hx.2,xr])
  have M₀ : (T.zlo:ℝ)*(T.glo:ℝ)≤rx x*g x := mul_le_mul A.2.2.2.1 A.2.2.1.1
    (Rat.cast_nonneg.mpr hG.le) (sqrt_nonneg _)
  have Q : ((2*r*hhi l r - hlo (l^2) (r^2)
      +0.2518*((1-l)*hhi l r)
      +2*0.2518*0.324^2*hhi (l^2) (r^2)-4*0.2518*0.324*(T.zlo*T.glo):ℚ):ℝ)
      ≤((0.1898*hlo (l^2) (r^2):ℚ):ℝ) := Rat.cast_le.mpr hI
  have GG : T.l=l ∧ T.r=r := ⟨rfl,rfl⟩
  rw [GG.1,GG.2] at D₀ R₀
  push_cast at Q B
  refine ⟨G,diagSite_of_raw x XI G ?_⟩
  unfold D
  rw [←pow_two x]
  linarith only [Q,B.1,B.2,D₀,R₀,M₀]
#print axioms diagCert_sound

def diagCheck : Nat→ℚ→ℚ→Bool
  | 0,l,r => diagCert l r
  | n+1,l,r => if diagCert l r then true else diagCheck n l ((l+r)/2) && diagCheck n ((l+r)/2) r

theorem diagCheck_sound (n : Nat) (l r : ℚ) (C : diagCheck n l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : 0<g x ∧ diagSite x≤0.1898 := by
  induction n generalizing l r with
  | zero => exact diagCert_sound _ _ C _ hx
  | succ n ih =>
    rw [diagCheck] at C
    split at C
    · rename_i C'
      exact diagCert_sound _ _ C' _ hx
    · rw [Bool.and_eq_true] at C
      by_cases XII : x≤(((l+r)/2:ℚ):ℝ)
      · exact ih _ _ C.1 ⟨hx.1,XII⟩
      · exact ih _ _ C.2 ⟨(le_of_not_ge XII),hx.2⟩
#print axioms diagCheck_sound

set_option maxHeartbeats 0 in
theorem diag_high_accepted : diagCheck 24 0.71 0.9999=true := by native_decide

theorem actual_affine_high_square (x y : ℝ)
    (hx : x∈Icc (0.71:ℝ) 0.9999) (hy : y∈Icc (0.71:ℝ) 0.9999) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  have X := diagCheck_sound 24 0.71 0.9999 diag_high_accepted x (by push_cast; exact hx)
  have Y := diagCheck_sound 24 0.71 0.9999 diag_high_accepted y (by push_cast; exact hy)
  have Z : (1/2:ℝ)≤x*y :=
    (by norm_num : (1/2:ℝ)≤0.71*0.71).trans (mul_le_mul hx.1 hy.1 (by norm_num) (by linarith [hx.1]))
  exact diagonal_support_sharp_affine x y ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ Z X.1 Y.1 X.2 Y.2
#print axioms actual_affine_high_square
end FranklV22YZDiagonalOneDimensional
