import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic
namespace FranklV22YZStoppedInterior
open Set
def turnPoly (a A x : ℝ) := A*(1-2*x)+(2*a-1)*x^2
theorem curvature_turn (a A : ℝ) (ha : 0 < 2*a-1) (hA : 2*a-1 < A) :
    StrictAntiOn (turnPoly a A) (Icc 0 1) ∧
    ∃ x ∈ Ioo (0:ℝ) 1, turnPoly a A x = 0 := by
  have hmono : StrictAntiOn (turnPoly a A) (Icc 0 1) := by
    intro x hx y hy hxy
    have ht : 0 < (y-x)*(2*A-(2*a-1)*(x+y)) :=
      mul_pos (by linarith) (by nlinarith [mul_nonneg ha.le (show 0 ≤ 2-x-y by linarith [hx.2,hy.2])])
    unfold turnPoly
    nlinarith
  refine ⟨hmono,?_⟩
  have h0 : 0 < turnPoly a A 0 := by unfold turnPoly; nlinarith
  have h1 : turnPoly a A 1 < 0 := by unfold turnPoly; nlinarith
  have hcont : Continuous (turnPoly a A) := by unfold turnPoly; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0:ℝ) ∈ Icc (turnPoly a A 1) (turnPoly a A 0) from ⟨h1.le,h0.le⟩)
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩,he⟩
theorem endpoint_to_interior (G : ℝ → ℝ) (l a m b r : ℝ)
    (hla : l ≤ a) (ham : a ≤ m) (hmb : m ≤ b) (hbr : b ≤ r)
    (hleft : ConcaveOn ℝ (Icc l a) G) (hmid : ConvexOn ℝ (Icc a b) G)
    (hright : ConcaveOn ℝ (Icc b r) G) (hzero : G m = 0) (hder : HasDerivAt G 0 m)
    (hl : 0 ≤ G l) (hr : 0 ≤ G r) :
    ∀ x ∈ Icc l r, 0 ≤ G x := by
  have hm : m ∈ Icc a b := ⟨ham,hmb⟩
  have mid : ∀ x ∈ Icc a b, 0 ≤ G x := by
    intro x hx
    rcases lt_trichotomy x m with h | rfl | h
    · have H := hmid.slope_le_of_hasDerivAt hx hm h hder
      rw [slope_def_field, hzero, zero_sub] at H
      have J := (div_le_iff₀ (sub_pos.mpr h)).1 H
      linarith
    · rw [hzero]
    · have H := hmid.le_slope_of_hasDerivAt hm hx h hder
      rw [slope_def_field, hzero, sub_zero] at H
      exact (div_nonneg_iff.mp H).resolve_right (fun h' => not_le_of_gt (sub_pos.mpr h) h'.2) |>.1
  intro x hx
  by_cases ha : x ≤ a
  · have hseg : x ∈ segment ℝ l a := by rw [segment_eq_Icc hla]; exact ⟨hx.1,ha⟩
    exact (le_min hl (mid a ⟨le_rfl,ham.trans hmb⟩)).trans
      (hleft.ge_on_segment ⟨le_rfl,hla⟩ ⟨hla,le_rfl⟩ hseg)
  by_cases hb : x ≤ b
  · exact mid x ⟨le_of_not_ge ha,hb⟩
  · have hseg : x ∈ segment ℝ b r := by rw [segment_eq_Icc hbr]; exact ⟨le_of_not_ge hb,hx.2⟩
    exact (le_min (mid b ⟨ham.trans hmb,le_rfl⟩) hr).trans
      (hright.ge_on_segment ⟨le_rfl,hbr⟩ ⟨hbr,le_rfl⟩ hseg)
theorem stationary_in_middle (G : ℝ → ℝ) (l a m b r : ℝ)
    (hlm : l < m) (hmr : m < r)
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r)
    (hleft : StrictConcaveOn ℝ (Icc l a) G) (hmid : ConvexOn ℝ (Icc a b) G)
    (hright : StrictConcaveOn ℝ (Icc b r) G) (hzero : G m = 0) (hder : HasDerivAt G 0 m)
    (hl : 0 ≤ G l) (hr : 0 ≤ G r) :
    ∀ x ∈ Icc l r, 0 ≤ G x := by
  have ham : a ≤ m := by
    by_contra! h
    have H := hleft.lt_slope_of_hasDerivAt ⟨le_rfl,hla⟩ ⟨hlm.le,h.le⟩ hlm hder
    rw [slope_def_field, hzero, zero_sub] at H
    have J := (lt_div_iff₀ (sub_pos.mpr hlm)).1 H
    linarith
  have hmb : m ≤ b := by
    by_contra! h
    have H := hright.slope_lt_of_hasDerivAt ⟨h.le,hmr.le⟩ ⟨hbr,le_rfl⟩ hmr hder
    rw [slope_def_field, hzero, sub_zero] at H
    have J := (div_lt_iff₀ (sub_pos.mpr hmr)).1 H
    linarith
  exact endpoint_to_interior G l a m b r hla ham hmb hbr hleft.concaveOn hmid hright.concaveOn hzero hder hl hr
noncomputable def ratio (a b A x : ℝ) := b*x*(1-x)/(A-2*a*x+x^2)
theorem ratio_den_pos (a r x : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : 1 < a*(1-r)) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < a^2-r*a*(a-1)-2*a*x+x^2 := by
  have ha1 : 1 < a := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-r by linarith)
    linarith
  have hh : (a-1)^2 ≤ (a-x)^2 := pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) 2
  have hpos := mul_pos (sub_pos.mpr ha1) (show 0 < a*(1-r)-1 by linarith)
  nlinarith
theorem ratio_derivative (a b A x : ℝ) (hd : A-2*a*x+x^2 ≠ 0) :
    HasDerivAt (ratio a b A)
      (b*turnPoly a A x/(A-2*a*x+x^2)^2) x := by
  have hi := hasDerivAt_id x
  have hn := (hi.const_mul b).mul (hi.const_sub 1)
  have hd' := ((hasDerivAt_const x A).sub (hi.const_mul (2*a))).add (hi.pow 2)
  convert hn.div hd' hd using 1
  simp only [turnPoly,id_eq]
  ring
noncomputable def fit (a b x : ℝ) := x + b*x*(1-x)/(a-x)
noncomputable def fitD (a b x : ℝ) := 1+b-(b*a*(a-1))/(a-x)^2
theorem curvature_algebra (a b x : ℝ) (hax : a-x ≠ 0) (hb : 1+b ≠ 0)
    (hx : x ≠ 0) (hx1 : 1-x ≠ 0) (hd : fitD a b x ≠ 0)
    (hden : (a-x)^2-(b/(1+b))*a*(a-1) ≠ 0) :
    1 - fit a b x*(1-fit a b x)/(x*(1-x)*fitD a b x) =
    b*x*(1-x)/((a-x)^2-(b/(1+b))*a*(a-1)) := by
  let K := (a-x)^2*(1+b)-b*a*(a-1)
  have he : (a-x)^2-(b/(1+b))*a*(a-1) = K/(1+b) := by
    unfold K
    field_simp [hb]
  have hK : K ≠ 0 := by
    intro hh
    apply hden
    rw [he,hh,zero_div]
  have hu : fit a b x = x*(a-x+b*(1-x))/(a-x) := by
    unfold fit
    field_simp [hax]
    <;> ring
  have hv : 1-fit a b x = (1-x)*(a-x-b*x)/(a-x) := by
    rw [hu]
    field_simp [hax]
    ring
  have hw : fitD a b x = K/(a-x)^2 := by
    unfold fitD K
    field_simp [hax]
    ring
  rw [he,hv,hu,hw]
  field_simp [hb,hax,hx,hx1,hK]
  unfold K
  ring
end FranklV22YZStoppedInterior
#print axioms FranklV22YZStoppedInterior.curvature_turn
#print axioms FranklV22YZStoppedInterior.endpoint_to_interior
#print axioms FranklV22YZStoppedInterior.stationary_in_middle
#print axioms FranklV22YZStoppedInterior.ratio_den_pos
#print axioms FranklV22YZStoppedInterior.ratio_derivative
#print axioms FranklV22YZStoppedInterior.curvature_algebra
