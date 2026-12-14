import Suite.FranklV22YZAdaptiveSecondTier
import Suite.FranklV22YZS7Projection
import Suite.FranklV22YZE2SimpleDebit
namespace FranklV22YZS7Ray80
open Real Set Finset
open FranklV22YZS7Projection FranklV22YZExteriorGram FranklV22ShiftEntropyConcave
open FranklV22YZBreakpoints FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier
open FranklV22YZE2SimpleDebit FranklV22ShiftRatEntropy
def t : ℚ := 0.856
def om : ℚ := 0.21576*(1-1/(80^2:ℚ))
def atmax : ℚ := 2*t*Hhi t-Hlo (t^2)
def atmin : ℚ := 2*t*Hlo t-Hhi (t^2)
def prLo (l r : ℚ) : ℚ := l*Hlo t+t*hlo l r-hhi (l*t) (r*t)
def cell (l r : ℚ) : Bool :=
  let X := makeCell l r
  decide (X.Valid ∧ valid (l*t) ∧ valid (r*t) ∧
    (r*X.nhi)^2-(max 0 (prLo l r))^2/atmax≤om*X.glo^2)

private theorem anchorValid : valid t ∧ valid (t^2) ∧ 0<atmin := by decide +kernel
theorem anchor_bound : (atmin:ℝ)≤D (t:ℝ) (t:ℝ) ∧ D (t:ℝ) (t:ℝ)≤(atmax:ℝ) := by
  have H := bounded_h t anchorValid.1
  have K := bounded_h (t^2) anchorValid.2.1
  unfold atmin atmax D
  push_cast at K ⊢
  have W : 0≤(t:ℝ) := by norm_num [t]
  simp only [pow_two] at K ⊢
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left H.1 W,K.2],
    by nlinarith only [mul_le_mul_of_nonneg_left H.2 W,K.1]⟩
theorem anchor_pos : 0<D (t:ℝ) (t:ℝ) :=
  (Rat.cast_pos.mpr anchorValid.2.2).trans_le anchor_bound.1
private theorem gram_cross_nonneg (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) : 0≤D x y := by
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
theorem cell_sound (l r : ℚ) (H : cell l r=true) (x : ℝ) (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    orthogonalResidual x (t:ℝ) ≤ sqrt (om:ℝ)*g x := by
  obtain ⟨A,B,C,H⟩ := of_decide_eq_true H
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
    have Q := (bounded_h t anchorValid.1).1
    have Y : 0≤h (t:ℝ) := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg T.1 T.2
    unfold prLo D
    push_cast
    have Q0 : 0≤(Hlo t:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : 0≤Hlo t)
    have e : (hlo l r:ℝ)≤h x := E.1.1
    linarith only [J.2,mul_le_mul hx.1 Q Q0 X.1,mul_le_mul_of_nonneg_left e t0]
  have P0 : 0≤D x (t:ℝ) := by
    exact gram_cross_nonneg x (t:ℝ) X T
  have P : (((max 0 (prLo l r)):ℚ):ℝ) ≤ D x (t:ℝ) := by
    push_cast; exact max_le P0 M
  have P' : 0≤(((max 0 (prLo l r)):ℚ):ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have DD : 0≤D x x := gram_cross_nonneg x x X X
  have Dcap := pow_le_pow_left₀ (show 0≤f x by rw [f_eq]; positivity) E.2.1.2 2
  rw [f_eq,sq_sqrt DD] at Dcap
  have R : (((max 0 (prLo l r)):ℚ):ℝ)^2/(atmax:ℝ) ≤ (anchorProjection x (t:ℝ))^2 := by
    rw [anchorProjection,div_pow,sq_sqrt anchor_pos.le]
    have M := pow_le_pow_left₀ P' P 2
    exact (div_le_div_of_nonneg_left (sq_nonneg _) anchor_pos anchor_bound.2).trans
      (div_le_div_of_nonneg_right M anchor_pos.le)
  have BB : ((((r*(makeCell l r).nhi)^2-(max 0 (prLo l r))^2/atmax):ℚ):ℝ)≤
      ((om*(makeCell l r).glo^2:ℚ):ℝ) := Rat.cast_le.mpr H
  push_cast at BB Dcap R
  change D x x ≤ ((r:ℝ)*(makeCell l r).nhi)^2 at Dcap
  have HG : 0≤(makeCell l r).glo := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,H,_⟩ := A
    exact H
  have Q := pow_le_pow_left₀ (Rat.cast_nonneg.mpr HG) E.2.2.1.1 2
  have O : 0≤(om:ℝ) := by norm_num [om]
  have G := mul_le_mul_of_nonneg_left Q O
  have Hn : 0≤h (x^2) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg X.1 (sub_nonneg.2 X.2)])
  rw [show g x^2=h (x^2) by unfold g; exact sq_sqrt Hn] at G
  unfold orthogonalResidual g
  rw [←sqrt_mul O]
  apply sqrt_le_sqrt
  linarith only [BB,Dcap,R,G]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_ray80_compact : intervalCheck cell 24 0.05 0.993=true := by native_decide
theorem actual_ray80_compact (x : ℝ) (hx : x∈Icc (0.05:ℝ) 0.993) :
    orthogonalResidual x (t:ℝ) ≤ sqrt (om:ℝ)*g x :=
  intervalCheck_sound cell _ cell_sound 24 0.05 0.993 exact_ray80_compact x (by push_cast; exact hx)
#print axioms actual_ray80_compact
#print axioms cell_sound
#print axioms exact_ray80_compact
end FranklV22YZS7Ray80
