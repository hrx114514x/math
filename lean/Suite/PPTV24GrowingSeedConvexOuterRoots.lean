import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
namespace LeanSuite.PPTSlot
open Set
noncomputable section

/-- At the two simple real roots of the split collision (v=0,a),
a strictly convex h(v) has distinct and unique outer real branches.
This provides a positive-h route to the small complex exchange loop. -/
theorem seed_real_convex_two_outer_roots (f : ℝ→ℝ) (r a h : ℝ)
    (a0 : 0<a) (ar : a<r) (h0 : 0≤h)
    (fc : ContinuousOn f (Icc (-r) r))
    (cv : StrictConvexOn ℝ (Icc (-r) r) f)
    (f0 : f 0=0) (fa : f a=0) (l : h≤f (-r)) (u : h≤f r) :
    (∃! x : ℝ, x∈Icc (-r) 0∧f x=h) ∧
    (∃! x : ℝ, x∈Icc a r∧f x=h) := by
  have r0 : 0<r := a0.trans ar
  have p0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,r0.le⟩
  have pa : a∈Icc (-r) r := ⟨by linarith,ar.le⟩
  have left_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : x<0) : 0<f x := by
    have H := cv.slope_strict_mono_adjacent hx pa xx a0
    rw [f0,fa,sub_self,zero_div] at H
    exact (by
      have W := (div_lt_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have right_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : a<x) : 0<f x := by
    have H := cv.slope_strict_mono_adjacent p0 hx a0 xx
    rw [f0,fa,sub_self,zero_div] at H
    exact (by
      have W := (lt_div_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have LA : StrictAntiOn f (Icc (-r) 0) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨hx.1,hx.2.trans r0.le⟩
    have Y : y∈Icc (-r) r := ⟨hy.1,hy.2.trans r0.le⟩
    by_cases e : y=0
    · subst y
      rw [f0]
      exact left_pos x X xy
    · have y0 : y<0 := lt_of_le_of_ne hy.2 e
      have h1 := cv.slope_strict_mono_adjacent X p0 xy y0
      rw [f0] at h1
      have P : 0<f y := left_pos y Y y0
      have h2 : (0-f y)/(0-y)<0 := div_neg_of_neg_of_pos (sub_neg.mpr P) (sub_pos.mpr y0)
      have h3 := (div_lt_iff₀ (sub_pos.mpr xy)).mp (h1.trans h2)
      linarith
  have RA : StrictMonoOn f (Icc a r) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨by linarith [hx.1],hx.2⟩
    have Y : y∈Icc (-r) r := ⟨by linarith [hy.1],hy.2⟩
    by_cases e : x=a
    · subst x
      rw [fa]
      exact right_pos y Y xy
    · have xa : a<x := lt_of_le_of_ne hx.1 (Ne.symm e)
      have h1 := cv.slope_strict_mono_adjacent pa Y xa xy
      rw [fa] at h1
      have P := right_pos x X xa
      have h2 : 0<(f x-0)/(x-a) := div_pos (sub_pos.mpr P) (sub_pos.mpr xa)
      have h3 := (lt_div_iff₀ (sub_pos.mpr xy)).mp (h2.trans h1)
      linarith
  constructor
  · have C : ContinuousOn f (Icc (-r) 0) := fc.mono (fun x hx=>⟨hx.1,hx.2.trans r0.le⟩)
    have H := intermediate_value_Icc' (show -r≤0 by linarith) C
      (show h∈Icc (f 0) (f (-r)) from ⟨by rwa [f0],l⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>LA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩
  · have C : ContinuousOn f (Icc a r) := fc.mono (fun x hx=>⟨by linarith [hx.1],hx.2⟩)
    have H := intermediate_value_Icc ar.le C (show h∈Icc (f a) (f r) from ⟨by rwa [fa],u⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>RA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩

/-- At the two simple real roots of the split collision (v=0,a),
a strictly convex h(v) has distinct and unique outer real branches.
This provides a positive-h route to the small complex exchange loop. -/
theorem seed_real_convex_two_outer_roots_closed (f : ℝ→ℝ) (r a h : ℝ)
    (a0 : 0≤a) (ar : a<r) (h0 : 0≤h)
    (fc : ContinuousOn f (Icc (-r) r))
    (cv : StrictConvexOn ℝ (Icc (-r) r) f)
    (f0 : f 0=0) (fa : f a=0) (stat : a=0 → HasDerivAt f 0 0) (l : h≤f (-r)) (u : h≤f r) :
    (∃! x : ℝ, x∈Icc (-r) 0∧f x=h) ∧
    (∃! x : ℝ, x∈Icc a r∧f x=h) := by
  have r0 : 0<r := a0.trans_lt ar
  have p0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,r0.le⟩
  have pa : a∈Icc (-r) r := ⟨by linarith,ar.le⟩
  have left_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : x<0) : 0<f x := by
    have H : (0-f x)/(0-x)<0 := by
      rcases a0.eq_or_lt with ea|ea
      · have P := cv.slope_lt_of_hasDerivAt hx p0 xx (stat ea.symm)
        simpa [slope_def_field,f0] using P
      · have P := cv.slope_strict_mono_adjacent hx pa xx ea
        simpa [f0,fa] using P
    exact (by
      have W := (div_lt_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have right_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : a<x) : 0<f x := by
    have H : 0<(f x-0)/(x-a) := by
      rcases a0.eq_or_lt with ea|ea
      · have xx' : 0<x := a0.trans_lt xx
        have P := cv.lt_slope_of_hasDerivAt p0 hx xx' (stat ea.symm)
        simpa [←ea,slope_def_field,f0] using P
      · have P := cv.slope_strict_mono_adjacent p0 hx ea xx
        simpa [f0,fa] using P
    exact (by
      have W := (lt_div_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have LA : StrictAntiOn f (Icc (-r) 0) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨hx.1,hx.2.trans r0.le⟩
    have Y : y∈Icc (-r) r := ⟨hy.1,hy.2.trans r0.le⟩
    by_cases e : y=0
    · subst y
      rw [f0]
      exact left_pos x X xy
    · have y0 : y<0 := lt_of_le_of_ne hy.2 e
      have h1 := cv.slope_strict_mono_adjacent X p0 xy y0
      rw [f0] at h1
      have P : 0<f y := left_pos y Y y0
      have h2 : (0-f y)/(0-y)<0 := div_neg_of_neg_of_pos (sub_neg.mpr P) (sub_pos.mpr y0)
      have h3 := (div_lt_iff₀ (sub_pos.mpr xy)).mp (h1.trans h2)
      linarith
  have RA : StrictMonoOn f (Icc a r) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨by linarith [hx.1],hx.2⟩
    have Y : y∈Icc (-r) r := ⟨by linarith [hy.1],hy.2⟩
    by_cases e : x=a
    · subst x
      rw [fa]
      exact right_pos y Y xy
    · have xa : a<x := lt_of_le_of_ne hx.1 (Ne.symm e)
      have h1 := cv.slope_strict_mono_adjacent pa Y xa xy
      rw [fa] at h1
      have P := right_pos x X xa
      have h2 : 0<(f x-0)/(x-a) := div_pos (sub_pos.mpr P) (sub_pos.mpr xa)
      have h3 := (lt_div_iff₀ (sub_pos.mpr xy)).mp (h2.trans h1)
      linarith
  constructor
  · have C : ContinuousOn f (Icc (-r) 0) := fc.mono (fun x hx=>⟨hx.1,hx.2.trans r0.le⟩)
    have H := intermediate_value_Icc' (show -r≤0 by linarith) C
      (show h∈Icc (f 0) (f (-r)) from ⟨by rwa [f0],l⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>LA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩
  · have C : ContinuousOn f (Icc a r) := fc.mono (fun x hx=>⟨by linarith [hx.1],hx.2⟩)
    have H := intermediate_value_Icc ar.le C (show h∈Icc (f a) (f r) from ⟨by rwa [fa],u⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>RA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩

theorem seed_real_convex_outer_structure (f : ℝ→ℝ) (r a h : ℝ)
    (a0 : 0≤a) (ar : a<r) (h0 : 0≤h)
    (fc : ContinuousOn f (Icc (-r) r))
    (cv : StrictConvexOn ℝ (Icc (-r) r) f)
    (f0 : f 0=0) (fa : f a=0) (stat : a=0 → HasDerivAt f 0 0) (l : h≤f (-r)) (u : h≤f r) :
    StrictAntiOn f (Icc (-r) 0) ∧ StrictMonoOn f (Icc a r) ∧
    (∃! x : ℝ, x∈Icc (-r) 0∧f x=h) ∧
    (∃! x : ℝ, x∈Icc a r∧f x=h) := by
  have r0 : 0<r := a0.trans_lt ar
  have p0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,r0.le⟩
  have pa : a∈Icc (-r) r := ⟨by linarith,ar.le⟩
  have left_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : x<0) : 0<f x := by
    have H : (0-f x)/(0-x)<0 := by
      rcases a0.eq_or_lt with ea|ea
      · have P := cv.slope_lt_of_hasDerivAt hx p0 xx (stat ea.symm)
        simpa [slope_def_field,f0] using P
      · have P := cv.slope_strict_mono_adjacent hx pa xx ea
        simpa [f0,fa] using P
    exact (by
      have W := (div_lt_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have right_pos (x : ℝ) (hx : x∈Icc (-r) r) (xx : a<x) : 0<f x := by
    have H : 0<(f x-0)/(x-a) := by
      rcases a0.eq_or_lt with ea|ea
      · have xx' : 0<x := a0.trans_lt xx
        have P := cv.lt_slope_of_hasDerivAt p0 hx xx' (stat ea.symm)
        simpa [←ea,slope_def_field,f0] using P
      · have P := cv.slope_strict_mono_adjacent p0 hx ea xx
        simpa [f0,fa] using P
    exact (by
      have W := (lt_div_iff₀ (sub_pos.mpr xx)).mp H
      linarith)
  have LA : StrictAntiOn f (Icc (-r) 0) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨hx.1,hx.2.trans r0.le⟩
    have Y : y∈Icc (-r) r := ⟨hy.1,hy.2.trans r0.le⟩
    by_cases e : y=0
    · subst y
      rw [f0]
      exact left_pos x X xy
    · have y0 : y<0 := lt_of_le_of_ne hy.2 e
      have h1 := cv.slope_strict_mono_adjacent X p0 xy y0
      rw [f0] at h1
      have P : 0<f y := left_pos y Y y0
      have h2 : (0-f y)/(0-y)<0 := div_neg_of_neg_of_pos (sub_neg.mpr P) (sub_pos.mpr y0)
      have h3 := (div_lt_iff₀ (sub_pos.mpr xy)).mp (h1.trans h2)
      linarith
  have RA : StrictMonoOn f (Icc a r) := by
    intro x hx y hy xy
    have X : x∈Icc (-r) r := ⟨by linarith [hx.1],hx.2⟩
    have Y : y∈Icc (-r) r := ⟨by linarith [hy.1],hy.2⟩
    by_cases e : x=a
    · subst x
      rw [fa]
      exact right_pos y Y xy
    · have xa : a<x := lt_of_le_of_ne hx.1 (Ne.symm e)
      have h1 := cv.slope_strict_mono_adjacent pa Y xa xy
      rw [fa] at h1
      have P := right_pos x X xa
      have h2 : 0<(f x-0)/(x-a) := div_pos (sub_pos.mpr P) (sub_pos.mpr xa)
      have h3 := (lt_div_iff₀ (sub_pos.mpr xy)).mp (h2.trans h1)
      linarith
  refine ⟨LA,RA,?_,?_⟩
  · have C : ContinuousOn f (Icc (-r) 0) := fc.mono (fun x hx=>⟨hx.1,hx.2.trans r0.le⟩)
    have H := intermediate_value_Icc' (show -r≤0 by linarith) C
      (show h∈Icc (f 0) (f (-r)) from ⟨by rwa [f0],l⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>LA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩
  · have C : ContinuousOn f (Icc a r) := fc.mono (fun x hx=>⟨by linarith [hx.1],hx.2⟩)
    have H := intermediate_value_Icc ar.le C (show h∈Icc (f a) (f r) from ⟨by rwa [fa],u⟩)
    obtain ⟨v,vM,vEq⟩ := H
    exact ⟨v,⟨vM,vEq⟩,fun w hw=>RA.injOn hw.1 vM (hw.2.trans vEq.symm)⟩

#print axioms seed_real_convex_outer_structure
#print axioms seed_real_convex_two_outer_roots_closed
#print axioms seed_real_convex_two_outer_roots
end
end LeanSuite.PPTSlot
