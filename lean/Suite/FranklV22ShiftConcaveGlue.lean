import Mathlib.Analysis.Convex.Deriv

namespace FranklV22ShiftConcaveGlue
open Set

/-- Two concave pieces glue at a common value when the left derivative
at the join is at least the right derivative. -/
theorem concave_glue {f g : ℝ→ℝ} {l a r d e : ℝ} (ha : l≤a) (ha' : a≤r)
    (hf : ConcaveOn ℝ (Icc l a) f) (hg : ConcaveOn ℝ (Icc a r) g)
    (heq : f a=g a) (hd : HasDerivAt f d a) (he : HasDerivAt g e a) (hde : e≤d) :
    ConcaveOn ℝ (Icc l r) (fun x => if x≤a then f x else g x) := by
  let F := fun x => if x≤a then f x else g x
  change ConcaveOn ℝ (Icc l r) F
  have hl (x : ℝ) (hx : x≤a) : F x=f x := if_pos hx
  have hr (x : ℝ) (hx : a≤x) : F x=g x := by
    rcases eq_or_lt_of_le hx with rfl | hx
    · rw [hl a le_rfl,heq]
    · exact if_neg (not_le.mpr hx)
  have hcross {x z : ℝ} (hx : l≤x) (hxa : x<a) (haz : a<z) (hz : z≤r) :
      (F z-F a)/(z-a)≤(F a-F x)/(a-x) := by
    rw [hr z haz.le,hr a le_rfl,←slope_def_field,←heq,hl x hxa.le,←slope_def_field]
    exact (hg.slope_le_of_hasDerivAt ⟨le_rfl,ha'⟩ ⟨haz.le,hz⟩ haz he).trans
      (hde.trans (hf.le_slope_of_hasDerivAt ⟨hx,hxa.le⟩ ⟨ha,le_rfl⟩ hxa hd))
  have hstep {x y z c : ℝ} (hxy : x<y) (hyz : y<z)
      (h1 : (F y-F x)/(y-x)≤c) (h2 : (F z-F y)/(z-y)≤c) :
      (F z-F x)/(z-x)≤c := by
    have h1' := (div_le_iff₀ (sub_pos.mpr hxy)).mp h1
    have h2' := (div_le_iff₀ (sub_pos.mpr hyz)).mp h2
    apply (div_le_iff₀ (sub_pos.mpr (hxy.trans hyz))).mpr
    linarith only [h1',h2']
  have hstep' {x y z c : ℝ} (hxy : x<y) (hyz : y<z)
      (h1 : c≤(F y-F x)/(y-x)) (h2 : c≤(F z-F y)/(z-y)) :
      c≤(F z-F x)/(z-x) := by
    have h1' := (le_div_iff₀ (sub_pos.mpr hxy)).mp h1
    have h2' := (le_div_iff₀ (sub_pos.mpr hyz)).mp h2
    apply (le_div_iff₀ (sub_pos.mpr (hxy.trans hyz))).mpr
    linarith only [h1',h2']
  refine concaveOn_iff_slope_anti_adjacent.mpr ⟨convex_Icc l r,?_⟩
  intro x y z hx hz hxy hyz
  by_cases hza : z≤a
  · simp only [hl x ((hxy.trans hyz).le.trans hza),hl y (hyz.le.trans hza),hl z hza]
    exact hf.slope_anti_adjacent ⟨hx.1,(hxy.trans hyz).le.trans hza⟩ ⟨hz.1,hza⟩ hxy hyz
  by_cases hax : a≤x
  · simp only [hr x hax,hr y (hax.trans hxy.le),hr z (hax.trans (hxy.trans hyz).le)]
    exact hg.slope_anti_adjacent ⟨hax,hx.2⟩ ⟨hax.trans (hxy.trans hyz).le,hz.2⟩ hxy hyz
  have hxa := lt_of_not_ge hax
  have haz := lt_of_not_ge hza
  rcases lt_trichotomy y a with hya | rfl | hay
  · have hl' : (F a-F y)/(a-y)≤(F y-F x)/(y-x) := by
      rw [hl a le_rfl,hl y hya.le,hl x hxa.le]
      exact hf.slope_anti_adjacent ⟨hx.1,hxa.le⟩ ⟨ha,le_rfl⟩ hxy hya
    exact hstep hya haz hl' ((hcross (hx.1.trans hxy.le) hya haz hz.2).trans hl')
  · exact hcross hx.1 hxa haz hz.2
  · have hr' : (F z-F y)/(z-y)≤(F y-F a)/(y-a) := by
      rw [hr z haz.le,hr y hay.le,hr a le_rfl]
      exact hg.slope_anti_adjacent ⟨le_rfl,ha'⟩ ⟨haz.le,hz.2⟩ hay hyz
    exact hstep' hxa hay (hr'.trans (hcross hx.1 hxa hay (hyz.le.trans hz.2))) hr'

end FranklV22ShiftConcaveGlue
#print axioms FranklV22ShiftConcaveGlue.concave_glue
