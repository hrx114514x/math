import Suite.FranklV10MaskedKLDefect

namespace FranklV10MaskedKLContraction
open Set Real FranklV10MaskedKLCoeff FranklV10MaskedKLDefect
noncomputable section

/-- Scalar binary relative entropy contraction (13). The proof uses
the single change of sign of the second derivative of its exact defect. -/
theorem kl_contraction {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    (∀ u∈Icc (0:ℝ) 1,bernKL (t*s) (t*u)≤KLk s t*bernKL s u) ∧
      (∀ u∈Ioc s (1:ℝ),bernKL (t*s) (t*u)<KLk s t*bernKL s u) := by
  let K := KLk s t
  let F := klDefect s t
  let D := klDefect' s t
  obtain ⟨hKs,hKt⟩ := KLk_sandwich hs hs' ht ht'
  have hK₁ : K<1 := hKt.trans ht'
  have hm : 0<t*(1-K) := mul_pos ht (sub_pos.mpr hK₁)
  let d := (t-K)/(t*(1-K))
  have hd : 0<d := div_pos (sub_pos.mpr hKt) hm
  have hdprod : t*(1-K)*d=t-K := by unfold d; field_simp
  have hpos (x : ℝ) (hx : x≤1) : 0<1-t*x :=
    sub_pos.mpr ((mul_le_of_le_one_right ht.le hx).trans_lt ht')
  have he (x : ℝ) (hx : x≤1) : (K-KLratio x t)*(1-t*x)=t*(1-K)*(x-d) := by
    calc
      _ = t*(1-K)*x-(t-K) := by
        unfold KLratio
        rw [sub_mul,div_mul_cancel₀ _ (hpos x hx).ne']
        ring
      _ = t*(1-K)*x-t*(1-K)*d := by rw [hdprod]
      _ = _ := by ring
  have hds : d<s := by
    have h₀ : 0<(K-KLratio s t)*(1-t*s) := mul_pos (sub_pos.mpr hKs) (hpos s hs'.le)
    rw [he s hs'.le] at h₀
    exact sub_pos.mp (pos_of_mul_pos_right h₀ hm.le)
  have hneg (x : ℝ) (hx : x≤d) : K-KLratio x t≤0 := by
    have hx₁ : x≤1 := hx.trans (hds.le.trans hs'.le)
    have h₀ : (K-KLratio x t)*(1-t*x)≤0 := by
      rw [he x hx₁]
      exact mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hx)
    exact nonpos_of_mul_nonpos_left h₀ (hpos x hx₁)
  have hstrict (x : ℝ) (hx : d<x) (hx₁ : x≤1) : 0<K-KLratio x t := by
    have h₀ : 0<(K-KLratio x t)*(1-t*x) := by
      rw [he x hx₁]
      exact mul_pos hm (sub_pos.mpr hx)
    exact pos_of_mul_pos_left h₀ (hpos x hx₁).le
  have hDD (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      HasDerivAt D ((K-KLratio x t)/(x*(1-x))) x :=
    klDefect_prime_derivative ht ht'.le hx.1 hx.2
  have hF (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F (D x) x :=
    klDefect_derivative ht ht'.le hx.1 hx.2
  have hFc : Continuous F := klDefect_continuous s t
  have hDs : D s=0 := klDefect_prime_at_s s t
  have hFs : F s=0 := klDefect_at_s s t
  have hF₀ : F 0=0 := klDefect_zero hs hs'
  have hDmono : StrictMonoOn D (Ico d 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico d 1)
    · intro x hx
      exact ((hDD x ⟨hd.trans_le hx.1,hx.2⟩).continuousAt).continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hDD x ⟨hd.trans hx.1,hx.2⟩).deriv]
      exact div_pos (hstrict x hx.1 hx.2.le) (mul_pos (hd.trans hx.1) (sub_pos.mpr hx.2))
  have hdiff {u v : ℝ} (hu : d≤u) (hv : v≤1) :
      DifferentiableOn ℝ F (Ioo u v) := by
    intro x hx
    exact (hF x ⟨hd.trans (hu.trans_lt hx.1),hx.2.trans_le hv⟩).differentiableAt.differentiableWithinAt
  have hright (u : ℝ) (hu : s<u) (hu₁ : u≤1) : 0<F u := by
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F hu hFc.continuousOn (hdiff hds.le hu₁)
    have hDx := hDmono ⟨hds.le,hs'⟩ ⟨hds.le.trans hx.1.le,hx.2.trans_le hu₁⟩ hx.1
    rw [hDs,← (hF x ⟨hs.trans hx.1,hx.2.trans_le hu₁⟩).deriv,he,hFs,sub_zero] at hDx
    simpa using (lt_div_iff₀ (sub_pos.mpr hu)).mp hDx
  have hmiddle (u : ℝ) (hu : d≤u) (hus : u≤s) : 0≤F u := by
    rcases eq_or_lt_of_le hus with rfl|hus'
    · rw [hFs]
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F hus' hFc.continuousOn (hdiff hu hs'.le)
    have hDx := hDmono ⟨hu.trans hx.1.le,hx.2.trans hs'⟩ ⟨hds.le,hs'⟩ hx.2
    rw [hDs,← (hF x ⟨hd.trans_le (hu.trans hx.1.le),hx.2.trans hs'⟩).deriv,he,hFs,zero_sub] at hDx
    have hn := (div_lt_iff₀ (sub_pos.mpr hus')).mp hDx
    linarith only [hn]
  have hconc : ConcaveOn ℝ (Icc 0 d) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := D)
      (f'' := fun u => (K-KLratio u t)/(u*(1-u))) (convex_Icc 0 d) hFc.continuousOn
    · rw [interior_Icc]
      intro x hx
      exact (hF x ⟨hx.1,hx.2.trans (hds.trans hs')⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact (hDD x ⟨hx.1,hx.2.trans (hds.trans hs')⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (hneg x hx.2.le)
        (mul_nonneg hx.1.le (sub_nonneg.mpr (hx.2.le.trans (hds.le.trans hs'.le))))
  have hleft (u : ℝ) (hu₀ : 0≤u) (hud : u≤d) : 0≤F u := by
    let v := u/d
    have hv₀ : 0≤v := div_nonneg hu₀ hd.le
    have hv₁ : v≤1 := (div_le_one hd).mpr hud
    have hh := hconc.2 (show (0:ℝ)∈Icc 0 d from ⟨le_rfl,hd.le⟩)
      (show d∈Icc 0 d from ⟨hd.le,le_rfl⟩) (sub_nonneg.mpr hv₁) hv₀ (by ring)
    simp only [smul_eq_mul,hF₀,mul_zero,zero_add] at hh
    have hev : v*d=u := by unfold v; field_simp
    rw [hev] at hh
    exact (mul_nonneg hv₀ (hmiddle d le_rfl hds.le)).trans hh
  constructor
  · intro u hu
    apply sub_nonneg.mp
    change 0≤F u
    by_cases hud : u≤d
    · exact hleft u hu.1 hud
    by_cases hus : u≤s
    · exact hmiddle u (le_of_not_ge hud) hus
    · exact (hright u (lt_of_not_ge hus) hu.2).le
  · intro u hu
    exact sub_pos.mp (hright u hu.1 hu.2)

end
end FranklV10MaskedKLContraction
#print axioms FranklV10MaskedKLContraction.kl_contraction
