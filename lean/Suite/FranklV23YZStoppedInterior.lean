import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas
import Suite.FranklV22YZStoppedGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
namespace FranklV23YZStoppedInterior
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
theorem fit_strict_derivative (a b x : ℝ) (hax : a-x ≠ 0) :
    HasStrictDerivAt (fit a b) (fitD a b x) x := by
  have hi := hasStrictDerivAt_id x
  have hN := (hi.const_mul b).mul (hi.const_sub 1)
  have hD := hi.const_sub a
  have h := hi.add (hN.div hD hax)
  convert h using 1
  simp only [fitD,id_eq]
  field_simp [hax]
  ring
theorem fit_local_inverse (a b x : ℝ) (hax : a-x ≠ 0) (hd : fitD a b x ≠ 0) :
    ∃ I : ℝ→ℝ, HasStrictDerivAt I (fitD a b x)⁻¹ (fit a b x) ∧
      I (fit a b x) = x ∧ ∀ᶠ y in nhds (fit a b x), fit a b (I y) = y := by
  let hf := fit_strict_derivative a b x hax
  let hi := hf.hasStrictFDerivAt_equiv hd
  refine ⟨hf.localInverse _ _ _ hd, hf.to_localInverse hd, ?_, ?_⟩
  · exact hi.localInverse_apply_image
  · exact hi.eventually_right_inverse
theorem fit_onto (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a)
    (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, fit a b x = p := by
  change ∃ x ∈ Icc (0:ℝ) 1, FranklV22YZStoppedGeometry.mapP a b x = p
  obtain ⟨_,h0,h1⟩ := FranklV22YZStoppedGeometry.stopped_map_strict hb ha
  have hcont : ContinuousOn (FranklV22YZStoppedGeometry.mapP a b) (Icc (0:ℝ) 1) := by
    intro x hx
    have hh := FranklV22YZStoppedGeometry.stopped_map_derivative (a:=a) (b:=b)
      (show 1<a by linarith) hx.2
    exact hh.continuousAt.continuousWithinAt
  exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont (by simpa only [h0,h1] using hp)
noncomputable def fitInv (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a) (p : ℝ) :=
  if hp : p ∈ Icc (0:ℝ) 1 then Classical.choose (fit_onto a b hb ha p hp) else 0
theorem fitInv_spec (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a) (p : ℝ)
    (hp : p ∈ Icc (0:ℝ) 1) :
    fitInv a b hb ha p ∈ Icc (0:ℝ) 1 ∧ fit a b (fitInv a b hb ha p) = p := by
  unfold fitInv
  rw [dif_pos hp]
  exact Classical.choose_spec (fit_onto a b hb ha p hp)
theorem fitInv_hasDerivAt (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a) (x : ℝ)
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : fitD a b x ≠ 0) :
    HasDerivAt (fitInv a b hb ha) (fitD a b x)⁻¹ (fit a b x) := by
  obtain ⟨I,hi,hix,hir⟩ := fit_local_inverse a b x (by linarith [hx.2]) hd
  have J := FranklV22YZStoppedGeometry.stopped_map_strict hb ha
  have hmono : StrictMonoOn (fit a b) (Icc (0:ℝ) 1) := J.1
  have hmid : fit a b x ∈ Ioo (0:ℝ) 1 := by
    have hl := hmono (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show x ∈ Icc 0 1 from ⟨hx.1.le,hx.2.le⟩) hx.1
    have hr := hmono (show x ∈ Icc 0 1 from ⟨hx.1.le,hx.2.le⟩) (show (1:ℝ) ∈ Icc 0 1 by norm_num) hx.2
    exact ⟨by simpa [fit] using hl,by simpa [fit] using hr⟩
  have hA : ∀ᶠ y in nhds (fit a b x), y ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds hmid.1 hmid.2
  have hB : ∀ᶠ y in nhds (fit a b x), I y ∈ Ioo (0:ℝ) 1 :=
    hi.hasDerivAt.continuousAt (by rw [hix]; exact Ioo_mem_nhds hx.1 hx.2)
  apply hi.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [hA,hB,hir] with y hy hIy he
  have hs := fitInv_spec a b hb ha y ⟨hy.1.le,hy.2.le⟩
  exact hmono.injOn hs.1 ⟨hIy.1.le,hIy.2.le⟩ (hs.2.trans he.symm)
theorem fitInv_continuousOn (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a) :
    ContinuousOn (fitInv a b hb ha) (Icc (0:ℝ) 1) := by
  let U := Icc (0:ℝ) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨hmono,h0,h1⟩ := FranklV22YZStoppedGeometry.stopped_map_strict hb ha
  change StrictMonoOn (fit a b) U at hmono
  change fit a b 0 = 0 at h0
  change fit a b 1 = 1 at h1
  have hm : MapsTo (fit a b) U U := by
    intro x hx
    exact ⟨by simpa only [h0] using hmono.monotoneOn (show (0:ℝ) ∈ U by norm_num [U]) hx hx.1,
      by simpa only [h1] using hmono.monotoneOn hx (show (1:ℝ) ∈ U by norm_num [U]) hx.2⟩
  let e : U ≃ U :=
    { toFun := fun x => ⟨fit a b x,hm x.2⟩
      invFun := fun x => ⟨fitInv a b hb ha x,(fitInv_spec a b hb ha x x.2).1⟩
      left_inv := fun x => Subtype.ext (hmono.injOn (fitInv_spec a b hb ha _ (hm x.2)).1 x.2
        (fitInv_spec a b hb ha _ (hm x.2)).2)
      right_inv := fun x => Subtype.ext (fitInv_spec a b hb ha x x.2).2 }
  have he : Continuous e := by
    apply Continuous.subtype_mk
    change Continuous (U.restrict (fit a b))
    apply continuousOn_iff_continuous_restrict.mp
    intro x hx
    exact (fit_strict_derivative a b x (by have := hx.2; linarith)).continuousAt.continuousWithinAt
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp he.continuous_symm_of_equiv_compact_to_t2)
theorem strict_peak_cuts (R : ℝ → ℝ) (x c : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hcont : ContinuousOn R (Icc 0 1)) (hinc : StrictMonoOn R (Icc 0 x))
    (hdec : StrictAntiOn R (Icc x 1)) (h0 : R 0 < c) (h1 : R 1 < c) (hc : c ≤ R x) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ x ∧ x ≤ u ∧ u < 1 ∧
      (∀ t ∈ Ioo 0 l, R t < c) ∧
      (∀ t ∈ Icc l u, c ≤ R t) ∧
      (∀ t ∈ Ioo u 1, R t < c) := by
  have hleft : ContinuousOn R (Icc 0 x) := hcont.mono (fun t ht => ⟨ht.1,ht.2.trans hx1.le⟩)
  have hright : ContinuousOn R (Icc x 1) := hcont.mono (fun t ht => ⟨hx.le.trans ht.1,ht.2⟩)
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc hx.le hleft (show c ∈ Icc (R 0) (R x) from ⟨h0.le,hc⟩)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hx1.le hright (show c ∈ Icc (R 1) (R x) from ⟨h1.le,hc⟩)
  have hL : 0 < l := lt_of_le_of_ne hl.1 (by rintro rfl; linarith)
  have hU : u < 1 := lt_of_le_of_ne hu.2 (by rintro rfl; linarith)
  refine ⟨l,u,hL,hl.2,hu.1,hU,?_,?_,?_⟩
  · intro t ht
    rw [← el]
    exact hinc ⟨ht.1.le,ht.2.le.trans hl.2⟩ hl ht.2
  · intro t ht
    by_cases H : t ≤ x
    · rw [← el]
      exact hinc.monotoneOn hl ⟨hL.le.trans ht.1,H⟩ ht.1
    · rw [← eu]
      exact hdec.antitoneOn ⟨le_of_not_ge H,ht.2.trans hu.2⟩ hu ht.2
  · intro t ht
    rw [← eu]
    exact hdec hu ⟨hu.1.trans ht.1.le,ht.2.le⟩ ht.1
theorem source_ratio_peak (a b r : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : 1 < a*(1-r)) :
    let A := a^2-r*a*(a-1)
    ∃ c ∈ Ioo (0:ℝ) 1,
      ContinuousOn (ratio a b A) (Icc 0 1) ∧
      StrictMonoOn (ratio a b A) (Icc 0 c) ∧ StrictAntiOn (ratio a b A) (Icc c 1) ∧
      ratio a b A 0 = 0 ∧ ratio a b A 1 = 0 := by
  dsimp only
  let A := a^2-r*a*(a-1)
  have ha1 : 1 < a := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-r by linarith)
    linarith
  have hA : 2*a-1 < A := by
    have hh := mul_pos (sub_pos.mpr ha1) (show 0 < a*(1-r)-1 by linarith)
    unfold A
    nlinarith
  obtain ⟨hturn,c,hc,hzero⟩ := curvature_turn a A (by linarith) hA
  have hden (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < A-2*a*x+x^2 := ratio_den_pos a r x hr hr1 ha hx
  have hcon : ContinuousOn (ratio a b A) (Icc 0 1) := fun x hx =>
    (ratio_derivative a b A x (hden x hx).ne').continuousAt.continuousWithinAt
  refine ⟨c,hc,hcon,?_,?_,by simp [ratio],by simp [ratio]⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcon.mono (fun x hx => ⟨hx.1,hx.2.trans hc.2.le⟩))
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le.trans hc.2.le⟩
    rw [(ratio_derivative a b A x (hden x hx').ne').deriv]
    have h := hturn hx' ⟨hc.1.le,hc.2.le⟩ hx.2
    rw [hzero] at h
    exact div_pos (mul_pos hb h) (sq_pos_of_pos (hden x hx'))
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcon.mono (fun x hx => ⟨hc.1.le.trans hx.1,hx.2⟩))
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hc.1.le.trans hx.1.le,hx.2.le⟩
    rw [(ratio_derivative a b A x (hden x hx').ne').deriv]
    have h := hturn ⟨hc.1.le,hc.2.le⟩ hx' hx.1
    rw [hzero] at h
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb h) (sq_pos_of_pos (hden x hx'))
theorem comparison_from_peak (G G' G'' R : ℝ → ℝ) (x m c : ℝ)
    (hx : x ∈ Ioo (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1)
    (hG : ContinuousOn G (Icc 0 1)) (hR : ContinuousOn R (Icc 0 1))
    (hinc : StrictMonoOn R (Icc 0 x)) (hdec : StrictAntiOn R (Icc x 1))
    (hR0 : R 0 < c) (hR1 : R 1 < c) (h0 : 0 ≤ G 0) (h1 : 0 ≤ G 1)
    (hm0 : G m = 0) (hstation : HasDerivAt G 0 m)
    (hD : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt G (G' u) u)
    (hDD : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt G' (G'' u) u)
    (hn : ∀ u ∈ Ioo (0:ℝ) 1, R u < c → G'' u < 0)
    (hp : ∀ u ∈ Ioo (0:ℝ) 1, c ≤ R u → 0 ≤ G'' u) :
    ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ G u := by
  have heq : Set.EqOn (deriv G) G' (Ioo (0:ℝ) 1) := fun u hu => (hD u hu).deriv
  have he (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : (deriv^[2] G) u = G'' u := by
    change deriv (deriv G) u = G'' u
    have H : deriv G =ᶠ[nhds u] G' := Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) (fun z hz => heq hz)
    rw [H.deriv_eq]
    exact (hDD u hu).deriv
  have hpeak : c ≤ R x := by
    by_contra hNot
    have hxlt : R x < c := lt_of_not_ge hNot
    have conc : StrictConcaveOn ℝ (Icc (0:ℝ) 1) G := by
      apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hG
      intro u hu
      rw [interior_Icc] at hu
      rw [he u hu]
      apply hn u hu
      apply lt_of_le_of_lt (b := R x) _ hxlt
      by_cases hux : u ≤ x
      · exact hinc.monotoneOn ⟨hu.1.le,hux⟩ ⟨hx.1.le,le_rfl⟩ hux
      · exact hdec.antitoneOn ⟨le_rfl,hx.2.le⟩ ⟨le_of_not_ge hux,hu.2.le⟩ (le_of_not_ge hux)
    have hh := conc.lt_slope_of_hasDerivAt ⟨le_rfl,by norm_num⟩ ⟨hm.1.le,hm.2.le⟩ hm.1 hstation
    rw [slope_def_field,hm0,zero_sub,sub_zero] at hh
    have H := (lt_div_iff₀ hm.1).1 hh
    linarith
  obtain ⟨l,u,hl,hlx,hxu,hu,hleft,hmid,hright⟩ :=
    strict_peak_cuts R x c hx.1 hx.2 hR hinc hdec hR0 hR1 hpeak
  have concL : StrictConcaveOn ℝ (Icc 0 l) G := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (hG.mono (fun z hz => ⟨hz.1,hz.2.trans (hlx.trans hx.2.le)⟩))
    intro z hz
    rw [interior_Icc] at hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans_le (hlx.trans hx.2.le)⟩
    rw [he z hz']
    exact hn z hz' (hleft z hz)
  have concR : StrictConcaveOn ℝ (Icc u 1) G := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (hG.mono (fun z hz => ⟨(hx.1.le.trans hxu).trans hz.1,hz.2⟩))
    intro z hz
    rw [interior_Icc] at hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨(hx.1.le.trans hxu).trans_lt hz.1,hz.2⟩
    rw [he z hz']
    exact hn z hz' (hright z hz)
  have conM : ConvexOn ℝ (Icc l u) G := by
    have sub : interior (Icc l u) ⊆ Ioo (0:ℝ) 1 := by
      rw [interior_Icc]
      exact fun z hz => ⟨hl.trans hz.1,hz.2.trans hu⟩
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=G') (f'':=G'') (convex_Icc _ _)
      (hG.mono (fun z hz => ⟨hl.le.trans hz.1,hz.2.trans hu.le⟩))
    · exact fun z hz => (hD z (sub hz)).hasDerivWithinAt
    · exact fun z hz => (hDD z (sub hz)).hasDerivWithinAt
    · exact fun z hz => hp z (sub hz) (hmid z (interior_subset hz))
  exact stationary_in_middle G 0 l m u 1 hm.1 hm.2 hl.le (hlx.trans hxu) hu.le concL conM concR hm0 hstation h0 h1
end FranklV23YZStoppedInterior
#print axioms FranklV23YZStoppedInterior.curvature_turn
#print axioms FranklV23YZStoppedInterior.endpoint_to_interior
#print axioms FranklV23YZStoppedInterior.stationary_in_middle
#print axioms FranklV23YZStoppedInterior.ratio_den_pos
#print axioms FranklV23YZStoppedInterior.ratio_derivative
#print axioms FranklV23YZStoppedInterior.curvature_algebra
#print axioms FranklV23YZStoppedInterior.fit_local_inverse
#print axioms FranklV23YZStoppedInterior.fitInv_hasDerivAt
#print axioms FranklV23YZStoppedInterior.fitInv_continuousOn
#print axioms FranklV23YZStoppedInterior.strict_peak_cuts
#print axioms FranklV23YZStoppedInterior.source_ratio_peak
#print axioms FranklV23YZStoppedInterior.comparison_from_peak
