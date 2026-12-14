import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22YZBreakpoints
import Suite.FranklV22YZSecondTierBreakpoints
namespace FranklV22YZClosedRateCell
open Set Real FranklV22ShiftEntropyConcave FranklV22ShiftRatEntropy
open FranklV22YZPlaneIntervals FranklV22YZBreakpoints FranklV22YZSecondTierBreakpoints
structure Cell where
  l : ℚ
  r : ℚ
  nlo : ℚ
  nhi : ℚ
  glo : ℚ
  ghi : ℚ
  zlo : ℚ
  zhi : ℚ

def hlo (a b : ℚ) : ℚ := min (Hlo a) (Hlo b)
def hhi (a b : ℚ) : ℚ := if b≤1/2 then Hhi b else if 1/2≤a then Hhi a else 0.694

def Cell.Valid (C : Cell) : Prop :=
  0≤C.l ∧ C.l<C.r ∧ C.r≤1 ∧
  valid C.l ∧ valid C.r ∧ valid (C.l^2) ∧ valid (C.r^2) ∧
  0≤C.nlo ∧ C.nlo^2*C.r^2≤2*C.r*Hlo C.r-Hhi (C.r^2) ∧
  0≤C.nhi ∧ (if C.l=0 then 1≤C.nhi else 2*C.l*Hhi C.l-Hlo (C.l^2)≤C.nhi^2*C.l^2) ∧
  0≤C.glo ∧ C.glo^2≤hlo (C.l^2) (C.r^2) ∧
  0≤C.ghi ∧ hhi (C.l^2) (C.r^2)≤C.ghi^2 ∧
  0≤C.zlo ∧ C.zlo^2≤(1-C.r)*hlo C.l C.r ∧
  0≤C.zhi ∧ (1-C.l)*hhi C.l C.r≤C.zhi^2
instance (C : Cell) : Decidable C.Valid := by unfold Cell.Valid; infer_instance
private theorem log_two_bound : log 2 < 0.694 := by
  have U := (FranklV22ShiftRatLog.base_log 2 (by norm_num)).2
  have E : FranklV22ShiftRatLog.hiBase 2 < (0.694:ℚ) := by decide +kernel
  have V : ((FranklV22ShiftRatLog.hiBase 2:ℚ):ℝ) < ((0.694:ℚ):ℝ) := Rat.cast_lt.mpr E
  push_cast at U V
  exact U.trans_lt V
theorem h_cert (a b : ℚ) (x : ℝ) (ha : 0≤(a:ℝ)) (hab : (a:ℝ)≤x) (hxb : x≤(b:ℝ))
    (hb : (b:ℝ)≤1) (hva : valid a) (hvb : valid b) :
    (hlo a b:ℝ)≤h x ∧ h x≤(hhi a b:ℝ) := by
  obtain ⟨lo,hi⟩ := h_closed_interval_bounds a x b ha hab hxb hb
  have A := bounded_h a hva
  have B := bounded_h b hvb
  constructor
  · unfold hlo
    rw [Rat.cast_min]
    exact (le_min ((min_le_left _ _).trans A.1) ((min_le_right _ _).trans B.1)).trans lo
  · unfold hhi
    split_ifs with h1 h2
    · have HH : (b:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr h1
      push_cast at HH
      exact (by simpa only [if_pos HH] using hi : h x ≤ h (b:ℝ)).trans B.2
    · have HH : ¬((b:ℝ)≤1/2) := by
        intro H; apply h1; apply (Rat.cast_le (K:=ℝ)).mp; push_cast; exact H
      have HT : (1:ℝ)/2 ≤ (a:ℝ) := by
        have E : ((1/2:ℚ):ℝ) ≤ (a:ℝ) := Rat.cast_le.mpr h2
        push_cast at E; exact E
      exact (by simpa only [if_neg HH,if_pos HT] using hi : h x ≤ h (a:ℝ)).trans A.2
    · have HH : ¬((b:ℝ)≤1/2) := by
        intro H; apply h1; apply (Rat.cast_le (K:=ℝ)).mp; push_cast; exact H
      have HT : ¬((1:ℝ)/2≤ (a:ℝ)) := by
        intro E; apply h2; apply (Rat.cast_le (K:=ℝ)).mp; push_cast; exact E
      push_cast
      exact (by simpa only [if_neg HH,if_neg HT] using hi : h x ≤ log 2).trans log_two_bound.le

theorem f_eq (x : ℝ) : FranklV22YZBreakpoints.f x = sqrt (FranklV22YZExteriorGram.D x x) := by
  unfold FranklV22YZBreakpoints.f FranklV22YZExteriorGram.D
  congr 1
  rw [pow_two]
  ring

theorem actual_cell_enclosure (C : Cell) (hv : C.Valid) (x : ℝ) (hlx : (C.l:ℝ)≤x) (hxr : x≤(C.r:ℝ)) :
    ((hlo C.l C.r:ℝ)≤h x ∧ h x≤(hhi C.l C.r:ℝ)) ∧
    (((C.l*C.nlo:ℚ):ℝ)≤FranklV22YZBreakpoints.f x ∧ FranklV22YZBreakpoints.f x≤((C.r*C.nhi:ℚ):ℝ)) ∧
    ((C.glo:ℝ)≤g x ∧ g x≤(C.ghi:ℝ)) ∧ ((C.zlo:ℝ)≤z x ∧ z x≤(C.zhi:ℝ)) := by
  obtain ⟨hl,hlr,hr,hvl,hvr,hvl2,hvr2,hnlo,hns,hni,hnH,hg0,hg1,hg2,hg3,hz0,hz1,hz2,hz3⟩ := hv
  have hl' : (0:ℝ)≤(C.l:ℝ) := Rat.cast_nonneg.mpr hl
  have hr' : (C.r:ℝ)≤1 := by exact_mod_cast hr
  have hrp : 0<(C.r:ℝ) := Rat.cast_pos.mpr (hl.trans_lt hlr)
  have hx0 : 0≤x := hl'.trans hlx
  have hx1 : x≤1 := hxr.trans hr'
  have H := h_cert C.l C.r x hl' hlx hxr hr' hvl hvr
  have H2 := h_cert (C.l^2) (C.r^2) (x^2) (by push_cast; positivity)
    (by push_cast; exact pow_le_pow_left₀ hl' hlx 2)
    (by push_cast; exact pow_le_pow_left₀ hx0 hxr 2)
    (by push_cast; simpa using pow_le_pow_left₀ hrp.le hr' 2) hvl2 hvr2
  have FL := f_closed_interval_bounds C.l x C.r hl' hlx hxr hr' hrp
  have N (y : ℝ) (hy : 0<y) : Fnorm y = sqrt (FranklV22YZExteriorGram.D y y/(y*y)) := f_norm_identity y hy
  have VLo : (C.nlo:ℝ)≤Fnorm (C.r:ℝ) := by
    rw [N _ hrp]
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (mul_pos hrp hrp)).2
    have Q : ((C.nlo^2*C.r^2:ℚ):ℝ) ≤ ((2*C.r*Hlo C.r-Hhi (C.r^2):ℚ):ℝ) := Rat.cast_le.mpr hns
    push_cast at Q
    have ee := (bounded_h C.r hvr).1
    have eb := (bounded_h (C.r^2) hvr2).2
    rw [Rat.cast_pow] at eb
    unfold FranklV22YZExteriorGram.D
    rw [←pow_two (C.r:ℝ)]
    linarith only [Q, mul_le_mul_of_nonneg_left ee (show 0≤2*(C.r:ℝ) by positivity),eb,
      show ((C.r:ℝ)^2)=(C.r:ℝ)*(C.r:ℝ) by ring]
  have VHi : (if (C.l:ℝ)=0 then 1 else Fnorm (C.l:ℝ)) ≤ (C.nhi:ℝ) := by
    by_cases E : C.l=0
    · rw [if_pos (by exact_mod_cast E)]
      rw [if_pos E] at hnH
      exact_mod_cast hnH
    · rw [if_neg (by exact_mod_cast E)]
      have hLp : 0 < (C.l:ℝ) := Rat.cast_pos.mpr (lt_of_le_of_ne hl (Ne.symm E))
      rw [N _ hLp]
      apply sqrt_le_iff.mpr
      refine ⟨Rat.cast_nonneg.mpr hni,?_⟩
      apply (div_le_iff₀ (mul_pos hLp hLp)).2
      rw [if_neg E] at hnH
      have Q : ((2*C.l*Hhi C.l-Hlo (C.l^2):ℚ):ℝ) ≤ ((C.nhi^2*C.l^2:ℚ):ℝ) := Rat.cast_le.mpr hnH
      push_cast at Q
      have ee := (bounded_h C.l hvl).2
      have eb := (bounded_h (C.l^2) hvl2).1
      rw [Rat.cast_pow] at eb
      unfold FranklV22YZExteriorGram.D
      rw [←pow_two (C.l:ℝ)]
      linarith only [Q, mul_le_mul_of_nonneg_left ee (show 0≤2*(C.l:ℝ) by positivity),eb,
        show ((C.l:ℝ)^2)=(C.l:ℝ)*(C.l:ℝ) by ring]
  refine ⟨H,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [f_eq,Rat.cast_mul]
    exact (mul_le_mul_of_nonneg_left VLo hl').trans FL.1
  · rw [f_eq,Rat.cast_mul]
    exact FL.2.trans (mul_le_mul_of_nonneg_left VHi hrp.le)
  · unfold g
    have T : ((C.glo^2:ℚ):ℝ) ≤ (hlo (C.l^2) (C.r^2):ℝ) := Rat.cast_le.mpr hg1
    rw [Rat.cast_pow] at T
    exact le_sqrt_of_sq_le (T.trans H2.1)
  · unfold g
    have T : (hhi (C.l^2) (C.r^2):ℝ) ≤ ((C.ghi^2:ℚ):ℝ) := Rat.cast_le.mpr hg3
    rw [Rat.cast_pow] at T
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hg2,H2.2.trans T⟩
  · unfold z
    have T : ((C.zlo^2:ℚ):ℝ) ≤ (((1-C.r)*hlo C.l C.r:ℚ):ℝ) := Rat.cast_le.mpr hz1
    push_cast at T
    have hnn : 0 ≤ h x := by
      rw [FranklV22ShiftLateScalar.h_eq_bin]
      exact binEntropy_nonneg hx0 hx1
    exact le_sqrt_of_sq_le (T.trans ((mul_le_mul_of_nonneg_left H.1 (sub_nonneg.mpr hr')).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hxr _) hnn)))
  · unfold z
    have T : (((1-C.l)*hhi C.l C.r:ℚ):ℝ) ≤ ((C.zhi^2:ℚ):ℝ) := Rat.cast_le.mpr hz3
    push_cast at T
    have hnn : 0 ≤ h x := by
      rw [FranklV22ShiftLateScalar.h_eq_bin]
      exact binEntropy_nonneg hx0 hx1
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hz2,
      (mul_le_mul (sub_le_sub_left hlx _) H.2 hnn (by linarith)).trans T⟩
end FranklV22YZClosedRateCell
#print axioms FranklV22YZClosedRateCell.actual_cell_enclosure
