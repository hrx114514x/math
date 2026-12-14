import Suite.FranklV22YZS7Ray80
import Suite.FranklV22YZS7Ledger
import Suite.FranklV22YZS7HighMass
import Suite.FranklV22YZS7Monotone
namespace FranklV22YZS7NormalizedCells
open FranklV22YZS7Ledger FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell
open FranklV22ShiftRatEntropy FranklV22YZE2SimpleDebit
open FranklV22YZS7Ray80 (t om atmin atmax)
def xDHi (x : ℚ) := 2*x*Hhi x-Hlo (x^2)
def xPLo (x : ℚ) := max 0 (x*Hlo t+t*Hlo x-Hhi (x*t))
def xPHi (x : ℚ) := max 0 (x*Hhi t+t*Hhi x-Hlo (x*t))
def d₁ (z : ℚ) := (1-z^2)/(1+z^2)
def d₂ (z : ℚ) := 2*z/(1+z^2)

def normalizedCell (a b A K Z q r : ℚ) : Bool :=
  let m := (q+r)/2
  let d := sqrtU (max 0 (xDHi q))
  let v := xPHi q/sqrtL atmin
  let R := sqrtU (max 0 (xDHi m-(xPLo m)^2/atmax))
  let Γ := sqrtL (max 0 (Hlo (r^2)))
  let L := sqrtL (1-r^2)
  let f := min (d/q) (a*(v/q)+b*(R/m+(r-q)/(2*L)))
  let Y := A*(Γ/r)+K*(Hlo r/r)+Z
  decide (
    0<q ∧ q<r ∧ r<1 ∧ valid q ∧ valid (q^2) ∧ valid (q*t) ∧
    valid m ∧ valid (m^2) ∧ valid (m*t) ∧ valid r ∧ valid (r^2) ∧
    0≤a ∧ 0≤b ∧ 0≤A ∧ 0≤K ∧
    0<sqrtL atmin ∧ (sqrtL atmin)^2≤atmin ∧
    0≤d ∧ xDHi q≤d^2 ∧ 0≤R ∧ xDHi m-(xPLo m)^2/atmax≤R^2 ∧
    0≤Γ ∧ Γ^2≤max 0 (Hlo (r^2)) ∧ 0<L ∧ L^2≤1-r^2 ∧
    0<sqrtL om ∧ (sqrtL om)^2≤om ∧ 0≤Y ∧ f≤sqrtL om*Y)

def tileSupport (p : PlaneTile) : ℚ×ℚ :=
  p.weights.foldl (fun (a,b) (j,w) =>
    if j=0 then (a+w,b+w) else
      let z := officialParams[j-1]!
      (a+w*d₁ z/sqrtU (1-p.left),b+w*d₂ z)) (0,0)

def lowerTile (j : ℕ) (p : PlaneTile) : Bool :=
  intervalCheck (normalizedCell (d₁ ((j:ℚ)/80)) (d₂ ((j:ℚ)/80))
    (tileSupport p).1 p.lam (p.cl-p.margin/4)) 28 0.05 0.993

def upperTile (j : ℕ) (p : PlaneTile) : Bool :=
  intervalCheck (normalizedCell (d₁ ((j:ℚ)/80)) (d₂ ((j:ℚ)/80))
    (tileSupport p).2 p.lam (max 0 p.ch-p.margin/4)) 28 0.993 0.9999999

def baselineRay (j : ℕ) : Bool :=
  intervalCheck (normalizedCell (d₁ ((j:ℚ)/80)) (d₂ ((j:ℚ)/80)) 1 0 0) 28 0.05 0.993
end FranklV22YZS7NormalizedCells
namespace FranklV22YZS7NormalizedCells
open Real Set Finset
open FranklV22YZS7Projection FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22ShiftEntropyConcave FranklV22YZS7Monotone FranklV22YZPlaneIntervals
open FranklV22YZS7Ray80 (anchor_bound anchor_pos t om atmin atmax)
open FranklV22YZS7Smooth FranklV22YZClosedRateCell FranklV22ShiftRatEntropy
open FranklV22YZAdaptiveSecondTier FranklV22YZE2SimpleDebit
private theorem tValid : valid t := by decide +kernel
private theorem tReal : (t:ℝ)∈Icc (0:ℝ) 1 := by norm_num [t]
private theorem tsReal : 0<(t:ℝ) := by norm_num [t]

theorem exact_diag_point (p : ℚ) (hp : 0≤p) (H : valid p) (K : valid (p^2)) :
    D (p:ℝ) (p:ℝ)≤(xDHi p:ℝ) := by
  have Hx := (bounded_h p H).2
  have Kx := (bounded_h (p^2) K).1
  push_cast at Kx
  unfold xDHi D
  push_cast
  rw [←pow_two]
  nlinarith only [mul_le_mul_of_nonneg_left Hx (Rat.cast_nonneg.mpr hp),Kx]
theorem exact_proj_point (p : ℚ) (hp : 0≤p) (H : valid p) (K : valid (p*t)) :
    ((p*Hlo t+t*Hlo p-Hhi (p*t):ℚ):ℝ)≤D (p:ℝ) (t:ℝ) ∧
      D (p:ℝ) (t:ℝ)≤(xPHi p:ℝ) := by
  have Hx := bounded_h p H
  have Tx := bounded_h t tValid
  have Kx := bounded_h (p*t) K
  push_cast at Kx
  constructor
  · unfold D
    push_cast
    linarith only [mul_le_mul_of_nonneg_left Tx.1 (Rat.cast_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left Hx.1 tReal.1,Kx.2]
  · unfold D xPHi
    push_cast
    apply le_max_of_le_right
    linarith only [mul_le_mul_of_nonneg_left Tx.2 (Rat.cast_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left Hx.2 tReal.1,Kx.1]

private theorem proj_square_lb (p : ℚ) (hp : 0≤p) (H : valid p) (K : valid (p*t)) :
    (xPLo p:ℝ)^2/(atmax:ℝ)≤(anchorProjection (p:ℝ) (t:ℝ))^2 := by
  have U := (exact_proj_point p hp H K).1
  have W : 0<(atmax:ℝ) := anchor_pos.trans_le anchor_bound.2
  unfold xPLo
  by_cases O : (0:ℚ)≤p*Hlo t+t*Hlo p-Hhi (p*t)
  · rw [max_eq_right O,anchorProjection,div_pow,sq_sqrt anchor_pos.le]
    have Q := pow_le_pow_left₀ (Rat.cast_nonneg.mpr O) U 2
    exact (div_le_div_of_nonneg_left (sq_nonneg _) anchor_pos anchor_bound.2).trans
      (div_le_div_of_nonneg_right Q anchor_pos.le)
  · rw [max_eq_left (le_of_not_ge O)]
    simp
    exact sq_nonneg _

theorem proj_le_f (x a b : ℝ) (X : x∈Icc (0:ℝ) 1) (H : a^2+b^2=1) :
    a*anchorProjection x (t:ℝ)+b*orthogonalResidual x (t:ℝ)≤f x := by
  let p := anchorProjection x (t:ℝ)
  let u := orthogonalResidual x (t:ℝ)
  have Q := residual_quadratic x x (t:ℝ) X X tReal anchor_pos 1 0
  have J : 0≤D x x-p^2 := by
    dsimp [p,anchorProjection]
    rw [div_pow,sq_sqrt anchor_pos.le]
    simpa using Q
  have R : p^2+u^2=D x x := by
    change p^2+(sqrt (D x x-p^2))^2=D x x
    rw [sq_sqrt J]
    ring
  rw [f_eq]
  apply le_sqrt_of_sq_le
  have W := sq_nonneg (b*p-a*u)
  change (a*p+b*u)^2≤D x x
  linear_combination W+(p^2+u^2)*H+R

theorem normalizedCell_sound (a b A K Z l r : ℚ)
    (C : normalizedCell a b A K Z l r=true)
    (ab : (a:ℝ)^2+(b:ℝ)^2=1)
    (x : ℝ) (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    (a:ℝ)*anchorProjection x (t:ℝ)+(b:ℝ)*orthogonalResidual x (t:ℝ) ≤
      sqrt (om:ℝ)*((A:ℝ)*g x+(K:ℝ)*h x+(Z:ℝ)*x) := by
  obtain ⟨hl,hlr,hr,Hl,Hl2,Hlt,Hm,Hm2,Hmt,Hr,Hr2,ha,hb,hA,hK,C₁,C₂,d0,dC,ρ0,ρC,
    g0,gC,L0,LC,S0,SC,F0,FC⟩ := of_decide_eq_true C
  let m : ℚ := (l+r)/2
  let d : ℚ := sqrtU (max 0 (xDHi l))
  let v : ℚ := xPHi l/sqrtL atmin
  let R : ℚ := sqrtU (max 0 (xDHi m-(xPLo m)^2/atmax))
  let Γ : ℚ := sqrtL (max 0 (Hlo (r^2)))
  let L : ℚ := sqrtL (1-r^2)
  let P := anchorProjection x (t:ℝ)
  let U := orthogonalResidual x (t:ℝ)
  have hl' : 0<(l:ℝ) := Rat.cast_pos.mpr hl
  have hr' : (r:ℝ)<1 := by exact_mod_cast hr
  have x0 := hl'.trans_le hx.1
  have lr' := hx.1.trans hx.2
  have hm' : 0<(m:ℝ) := by dsimp [m]; push_cast; linarith only [hl',lr']
  have r0 := x0.trans_le hx.2
  have X : x∈Icc (0:ℝ) 1 := ⟨x0.le,hx.2.trans hr'.le⟩
  have aa : 0≤(a:ℝ) := Rat.cast_nonneg.mpr ha
  have bb : 0≤(b:ℝ) := Rat.cast_nonneg.mpr hb
  have aA : 0≤(A:ℝ) := Rat.cast_nonneg.mpr hA
  have kK : 0≤(K:ℝ) := Rat.cast_nonneg.mpr hK
  have c : 0<(sqrtL atmin:ℝ) := Rat.cast_pos.mpr C₁
  have c' : (sqrtL atmin:ℝ)≤sqrt (D (t:ℝ) (t:ℝ)) :=
    le_sqrt_of_sq_le ((by exact_mod_cast C₂ : (sqrtL atmin:ℝ)^2≤(atmin:ℝ)).trans anchor_bound.1)
  have pLo : P/x≤(v:ℝ)/(l:ℝ) := by
    refine (pRate_antitone _ _ _ hl' hx.1 X.2 tsReal tReal.2 anchor_pos).trans ?_
    apply div_le_div_of_nonneg_right _ hl'.le
    unfold v anchorProjection
    push_cast
    exact (div_le_div_of_nonneg_right (exact_proj_point l hl.le Hl Hlt).2 (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr (le_max_left _ _)) c c')
  have dUp : f x/x≤(d:ℝ)/(l:ℝ) := by
    have F : f x/x≤f (l:ℝ)/(l:ℝ) := by
      simp_rw [f_eq]
      exact f_norm_antitone hl' hx.1 X.2
    apply F.trans
    apply div_le_div_of_nonneg_right _ hl'.le
    rw [f_eq]
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr d0,
      (exact_diag_point l hl.le Hl Hl2).trans (by exact_mod_cast dC : (xDHi l:ℝ)≤(d:ℝ)^2)⟩
  have rM : orthogonalResidual (m:ℝ) (t:ℝ)≤(R:ℝ) := by
    unfold orthogonalResidual
    apply sqrt_le_iff.mpr
    refine ⟨Rat.cast_nonneg.mpr ρ0,?_⟩
    have Qp := proj_square_lb m (Rat.cast_nonneg.mp hm'.le) Hm Hmt
    have Qd := exact_diag_point m (Rat.cast_nonneg.mp hm'.le) Hm Hm2
    have W : (xDHi m:ℝ) - (xPLo m:ℝ)^2/(atmax:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast ρC
    linarith only [Qp,Qd,W]
  have Lc : 0<(L:ℝ) := Rat.cast_pos.mpr L0
  have Lc' : (L:ℝ)≤sqrt (1-(r:ℝ)^2) :=
    le_sqrt_of_sq_le (by exact_mod_cast LC)
  have rUp : U/x≤(R:ℝ)/(m:ℝ)+((r:ℝ)-(l:ℝ))/(2*(L:ℝ)) := by
    have T := residual_midpoint_bound (l:ℝ) (r:ℝ) x (t:ℝ) hl' hr' hx tReal anchor_pos
    unfold residualRate at T
    have ME : (m:ℝ)=((l:ℝ)+(r:ℝ))/2 := by dsimp [m]; push_cast; ring
    rw [←ME] at T
    exact T.trans (add_le_add (div_le_div_of_nonneg_right rM hm'.le)
      (div_le_div_of_nonneg_left (sub_nonneg.2 lr') (by positivity : 0<2*(L:ℝ))
        (mul_le_mul_of_nonneg_left Lc' (by norm_num))))
  have u1 : ((a:ℝ)*P+(b:ℝ)*U)/x≤(d:ℝ)/(l:ℝ) :=
    (div_le_div_of_nonneg_right (proj_le_f x (a:ℝ) (b:ℝ) X ab) x0.le).trans dUp
  have u2 : ((a:ℝ)*P+(b:ℝ)*U)/x≤(a:ℝ)*((v:ℝ)/(l:ℝ))+
      (b:ℝ)*((R:ℝ)/(m:ℝ)+((r:ℝ)-(l:ℝ))/(2*(L:ℝ))) := by
    rw [add_div,mul_div_assoc,mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left pLo aa) (mul_le_mul_of_nonneg_left rUp bb)
  have Hh := (bounded_h r Hr).1
  have Hg : (Γ:ℝ)≤g (r:ℝ) := by
    unfold g
    apply le_sqrt_of_sq_le
    have G := (bounded_h (r^2) Hr2).1
    push_cast at G
    have r2 : (r:ℝ)^2∈Icc (0:ℝ) 1 :=
      ⟨sq_nonneg _,by nlinarith only [mul_nonneg r0.le (sub_nonneg.2 hr'.le),hr'.le]⟩
    have h0 : 0≤h ((r:ℝ)^2) := by
      rw [FranklV22ShiftLateScalar.h_eq_bin]
      exact binEntropy_nonneg r2.1 r2.2
    have C := (Rat.cast_le (K:=ℝ)).mpr gC
    push_cast at C
    exact C.trans (max_le h0 G)
  have Y : (A:ℝ)*((Γ:ℝ)/(r:ℝ))+(K:ℝ)*((Hlo r:ℝ)/(r:ℝ))+(Z:ℝ)≤
        (A:ℝ)*(g x/x)+(K:ℝ)*(h x/x)+(Z:ℝ) := by
    exact add_le_add_right (add_le_add
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right Hg r0.le).trans
        (gRate_antitone x (r:ℝ) x0 hx.2 hr'.le)) aA)
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right Hh r0.le).trans
        (hRate_antitone x (r:ℝ) x0 hx.2 hr'.le)) kK)) _
  have y0 := (Rat.cast_nonneg (K:=ℝ)).mpr F0
  have T := (Rat.cast_le (K:=ℝ)).mpr FC
  have scale : (sqrtL om:ℝ)≤sqrt (om:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast SC)
  push_cast at y0 T
  dsimp only [d,v,R,L,m] at u1 u2
  push_cast at u1 u2
  have B := (le_min u1 u2).trans
    (T.trans (mul_le_mul scale Y y0 (sqrt_nonneg _)))
  apply ((div_le_iff₀ x0).1 B).trans_eq
  field_simp [x0.ne'] <;> ring
#print axioms normalizedCell_sound
end FranklV22YZS7NormalizedCells
namespace FranklV22YZS7NormalizedCells
open FranklV22YZS7Ledger
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_all_baseline_ray_cells :
    (officialBaseline.all baselineRay)=true := by native_decide
#print axioms exact_all_baseline_ray_cells
end FranklV22YZS7NormalizedCells
