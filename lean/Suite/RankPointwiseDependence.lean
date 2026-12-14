import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

namespace PPTRank

/-- In the differential rank argument of three-by-n.tex, when one of the
two projected maps has rank at least two, dependence of their values
forces a single scalar relating the two linear maps, including on the
kernel. A frame consisting of two independent values is the rank witness. -/
theorem proportional_of_pointwise_proportional
    {K B E : Type*} [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup E] [Module K E]
    (f g : B →ₗ[K] E) {u v : B}
    (huv : LinearIndependent K ![f u, f v])
    (dep : ∀ y, f y ≠ 0 → ∃ c : K, g y = c • f y) :
    ∃ c : K, g = c • f := by
  have hu : f u ≠ 0 := by
    have h := huv.ne_zero 0
    exact h
  have hv : f v ≠ 0 := by
    have h := huv.ne_zero 1
    exact h
  obtain ⟨cu,hcu⟩ := dep u hu
  obtain ⟨cv,hcv⟩ := dep v hv
  have common_coeff {a b : B} (hl : LinearIndependent K ![f a, f b])
      {p q : K} (ha : g a = p • f a) (hb : g b = q • f b) : p = q := by
    have hab : f (a+b) ≠ 0 := by
      rw [map_add]
      intro hz
      have hh := hl.eq_zero_of_pair (s := 1) (t := 1) (by simpa using hz)
      exact one_ne_zero hh.1
    obtain ⟨r,hr⟩ := dep (a+b) hab
    rw [map_add, map_add, ha, hb, smul_add] at hr
    obtain ⟨hp,hq⟩ := hl.eq_of_pair hr
    exact hp.trans hq.symm
  have huv' := common_coeff huv hcu hcv
  rw [← huv'] at hcv
  refine ⟨cu, ?_⟩
  ext y
  change g y = cu • f y
  by_cases hy : f y = 0
  · have h₁ (w : B) (hw : f w ≠ 0) (hgw : g w = cu • f w) :
        ∃ s : K, g y = s • f w := by
      obtain ⟨c,hc⟩ := dep (y+w) (by simpa [hy] using hw)
      rw [map_add, map_add, hy, zero_add, hgw] at hc
      refine ⟨c-cu, ?_⟩
      rw [sub_smul, ← hc]
      abel
    obtain ⟨a,ha⟩ := h₁ u hu hcu
    obtain ⟨b,hb⟩ := h₁ v hv hcv
    have he := (huv.eq_zero_of_pair' (ha.symm.trans hb)).1
    simp [ha,he,hy]
  · obtain ⟨c,hc⟩ := dep y hy
    by_cases h : LinearIndependent K ![f y, f u]
    · rw [common_coeff h hc hcu] at hc
      exact hc
    · have h' : LinearIndependent K ![f y, f v] := by
        rw [LinearIndependent.pair_iff' hy] at h ⊢
        push_neg at h
        obtain ⟨a,ha⟩ := h
        intro b hb
        have han : a ≠ 0 := by
          intro he
          simp [he] at ha
          exact hu ha.symm
        have he : (b / a) • f u = f v := by
          rw [← ha, smul_smul, div_mul_cancel₀ _ han, hb]
        exact (LinearIndependent.pair_iff' hu).mp huv _ he
      rw [common_coeff h' hc hcv] at hc
      exact hc

#print axioms proportional_of_pointwise_proportional
end PPTRank
