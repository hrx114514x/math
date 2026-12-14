import Suite.FranklV10MaskedGlue
import Suite.FranklV10MaskedJensen

namespace FranklV10MaskedTheorem
open Set Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCurvature
open FranklV10MaskedGlue FranklV10MaskedJensen
noncomputable section

/-- Actual scalar truncation concavity, including zero and the cutoff point. -/
theorem truncated_concave {a x b : ℝ} (ha : 0≤a) (hax : a≤x) (hx : x≤1)
    (hb : 0<b) (hb' : b<1) :
    ConcaveOn ℝ (Icc 0 1) (fun t => bitEntropy (x*t)-maskC a b*x*(bitEntropy t+tailKL b t)) := by
  by_cases hx₀ : x=0
  · subst x
    simpa using concaveOn_const (bitEntropy 0) (convex_Icc (0:ℝ) 1)
  have hp : 0<x := lt_of_le_of_ne (ha.trans hax) (Ne.symm hx₀)
  let c := maskC a b
  let f := glue b (maskL x c) (maskR x c b)
  have hderiv (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
      HasDerivAt f (if u≤b then slopeL x c u else slopeR x c b u) u :=
    mask_glue_deriv hp hx hu.1 hu.2
  have hbit : Continuous bitEntropy :=
    entropyTerm_continuous.add (entropyTerm_continuous.comp (continuous_const.sub continuous_id))
  have hxbit : Continuous fun u : ℝ => bitEntropy (x*u) :=
    hbit.comp (continuous_const.mul continuous_id)
  have hLc : Continuous (maskL x c) := hxbit.sub (continuous_const.mul hbit)
  have hRc : Continuous (maskR x c b) := by unfold maskR; fun_prop
  have hfc : Continuous f := by
    apply hLc.if_le hRc continuous_id continuous_const
    intro u he
    change u=b at he
    subst u
    unfold maskL maskR bitEntropy entropyTerm
    ring
  have hlD (u : ℝ) (hu : u∈Ioc (0:ℝ) b) :
      ∃ d≤0, HasDerivAt (slopeL x c) d u := left_curvature ha hax hp hx hu.1 hu.2 hb'
  have hrD (u : ℝ) (hu : u∈Ico b (1:ℝ)) :
      ∃ d≤0, HasDerivAt (slopeR x c b) d u := right_curvature hp hx (hb.trans_le hu.1) hu.2
  have hla : AntitoneOn (slopeL x c) (Ioc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 b)
    · intro u hu
      exact ((hlD u hu).choose_spec.2.continuousAt).continuousWithinAt
    · intro u hu
      exact ((hlD u (interior_subset hu)).choose_spec.2.differentiableAt).differentiableWithinAt
    · intro u hu
      obtain ⟨d,hd,h⟩ := hlD u (interior_subset hu)
      rw [h.deriv]
      exact hd
  have hra : AntitoneOn (slopeR x c b) (Ico b 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico b 1)
    · intro u hu
      exact ((hrD u hu).choose_spec.2.continuousAt).continuousWithinAt
    · intro u hu
      exact ((hrD u (interior_subset hu)).choose_spec.2.differentiableAt).differentiableWithinAt
    · intro u hu
      obtain ⟨d,hd,h⟩ := hrD u (interior_subset hu)
      rw [h.deriv]
      exact hd
  have hm : AntitoneOn (deriv f) (Ioo 0 1) := by
    intro u hu v hv huv
    rw [(hderiv u hu).deriv,(hderiv v hv).deriv]
    by_cases hvb : v≤b
    · rw [if_pos (huv.trans hvb),if_pos hvb]
      exact hla ⟨hu.1,huv.trans hvb⟩ ⟨hv.1,hvb⟩ huv
    · rw [if_neg hvb]
      by_cases hub : u≤b
      · rw [if_pos hub]
        calc
          slopeR x c b v ≤ slopeR x c b b := hra ⟨le_rfl,hb'⟩ ⟨(lt_of_not_ge hvb).le,hv.2⟩ (lt_of_not_ge hvb).le
          _ = slopeL x c b := rfl
          _ ≤ slopeL x c u := hla ⟨hu.1,hub⟩ ⟨hb,le_rfl⟩ hub
      · rw [if_neg hub]
        exact hra ⟨(lt_of_not_ge hub).le,hu.2⟩ ⟨(lt_of_not_ge hvb).le,hv.2⟩ huv
  have hconc : ConcaveOn ℝ (Icc 0 1) f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hfc.continuousOn
    · rw [interior_Icc]
      exact fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt
    · simpa only [interior_Icc] using hm
  apply hconc.congr
  intro u hu
  by_cases hub : u≤b
  · simp [f,glue,tailKL,hub,maskL,c]
  · simp [f,glue,hub,maskR,c,truncated_entropy_affine hb hb' (lt_of_not_ge hub) hu.2]

end
end FranklV10MaskedTheorem
#print axioms FranklV10MaskedTheorem.truncated_concave
