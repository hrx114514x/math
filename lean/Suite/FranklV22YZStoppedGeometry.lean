import Suite.FranklV22YZStoppedTransfer
import Mathlib.Analysis.Convex.Deriv

namespace FranklV22YZStoppedGeometry
open Set
noncomputable section

def mapP (a b x : ℝ) := x+b*x*(1-x)/(a-x)

theorem stopped_map_derivative {a b x : ℝ} (ha : 1<a) (hx : x≤1) :
    HasDerivAt (mapP a b) (1+b-b*a*(a-1)/(a-x)^2) x := by
  have hd' : 0<a-x := sub_pos.mpr (hx.trans_lt ha)
  have hnum := (((hasDerivAt_id x).const_mul b).mul ((hasDerivAt_id x).const_sub 1))
  have hden := (hasDerivAt_id x).const_sub a
  have h := (hasDerivAt_id x).add (hnum.div hden hd'.ne')
  convert h using 1
  simp only [id_eq,mul_one]
  field_simp [hd'.ne']
  ring

/-- Source Lemma 8.13 Step 2: this map carries the unit interval
strictly increasingly from zero to one, given a>1+b. This is the
algebraic minimizing-parameter map; the KL minimizer proof is separate. -/
theorem stopped_map_strict {a b : ℝ} (hb : 0≤b) (ha : 1+b<a) :
    StrictMonoOn (mapP a b) (Icc 0 1) ∧ mapP a b 0=0 ∧ mapP a b 1=1 := by
  have ha1 : 1<a := by linarith only [ha,hb]
  refine ⟨?_,by simp [mapP],by simp [mapP]⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro x hx
    exact (stopped_map_derivative ha1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(stopped_map_derivative ha1 hx.2.le).deriv]
    have hD : 0<a-1 := sub_pos.mpr ha1
    have hD' : 0<a-x := sub_pos.mpr (hx.2.trans ha1)
    have frac : b*a*(a-1)/(a-x)^2 ≤ b*a/(a-1) := by
      have hs : b*a*(a-1)≥0 := by positivity
      have hd : (a-1)^2≤(a-x)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hD.le hD'.le)]
      calc
        _ ≤ b*a*(a-1)/(a-1)^2 := div_le_div_of_nonneg_left hs (pow_pos hD _) hd
        _ = _ := by field_simp [hD.ne'] <;> ring
    have hope : b*a/(a-1)<1+b := by
      apply (div_lt_iff₀ hD).mpr
      nlinarith only [ha]
    linarith only [frac,hope]

/-- Positivity of the denominator in the source's optimized
curvature ratio. -/
theorem stopped_curvature_den_positive {a θ x : ℝ} (ha : 1<a) (hθ : 1<θ*a) (hx : x≤1) :
    0<(a-x)^2-(1-θ)*a*(a-1) := by
  have hbase : 0<(a-1)*(θ*a-1) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hθ)
  have hgap : (a-1)^2≤(a-x)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0<(a-1)+(a-x) by linarith).le]
  nlinarith only [hbase,hgap]

end
end FranklV22YZStoppedGeometry
#print axioms FranklV22YZStoppedGeometry.stopped_map_strict
