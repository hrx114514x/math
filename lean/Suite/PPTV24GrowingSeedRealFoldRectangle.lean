import Mathlib.Analysis.Convex.Deriv
import Suite.PPTV24GrowingSeedActualFold
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
theorem seed_real_fold_rectangle_data (F : ℝ→ℝ→ℝ)
    (fc : ContDiffAt ℝ 2 (fun x : ℝ×ℝ => F x.1 x.2) 0)
    (f0 : ∀ᶠ a : ℝ in 𝓝 0, F a 0=0 ∧ F a a=0)
    (stat : HasDerivAt (F 0) 0 0)
    (cv : ∀ᶠ x : ℝ×ℝ in 𝓝 0, 0 < deriv (deriv (F x.1)) x.2)
    (P : ℝ×ℝ→Prop) (p : ∀ᶠ x : ℝ×ℝ in 𝓝 0, P x) :
    ∃ A r H : ℝ, 0<A ∧ A<r ∧ 0<H ∧
      ContinuousOn (fun x : ℝ×ℝ=>F x.1 x.2) (Icc 0 A ×ˢ Icc (-r) r) ∧
      (∀ a∈Icc 0 A,StrictConvexOn ℝ (Icc (-r) r) (F a)) ∧
      (∀ a∈Icc 0 A,F a 0=0 ∧ F a a=0) ∧
      (∀ a∈Icc 0 A,H≤F a (-r) ∧ H≤F a r) ∧
      (∀ x∈Icc 0 A ×ˢ Icc (-r) r,P x) := by
  have cc := fc.eventually (by decide)
  have joint : ∀ᶠ x : ℝ×ℝ in 𝓝 0,
      ContDiffAt ℝ 2 (fun x : ℝ×ℝ=>F x.1 x.2) x ∧
      0 < deriv (deriv (F x.1)) x.2 ∧ P x := by
    filter_upwards [cc,cv,p] with x a b c
    exact ⟨a,b,c⟩
  obtain ⟨ε,εp,εm⟩ := Metric.eventually_nhds_iff.mp joint
  let r := ε/2
  have rp : 0<r := by dsimp [r]; linarith
  have rε : r<ε := by dsimp [r]; linarith
  have temp (a v : ℝ) (ha : |a|≤r) (hv : v∈Icc (-r) r) :
      ContDiffAt ℝ 2 (fun x : ℝ×ℝ=>F x.1 x.2) (a,v) ∧
      0 < deriv (deriv (F a)) v ∧ P (a,v) := by
    apply εm
    rw [Prod.dist_eq]
    change max (dist a 0) (dist v 0)<ε
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact max_lt (ha.trans_lt rε) ((abs_le.mpr hv).trans_lt rε)
  have ss (a : ℝ) (ha : |a|≤r) : StrictConvexOn ℝ (Icc (-r) r) (F a) := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    · intro v hv
      apply ContinuousAt.continuousWithinAt
      exact (temp _ _ ha hv).1.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    · intro v hv
      exact (temp _ _ ha (interior_subset hv)).2.1
  have z0 : F 0 0=0 := (mem_of_mem_nhds f0).1
  have s0 := ss 0 (by simpa using rp.le)
  have v0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,rp.le⟩
  have vn : -r∈Icc (-r) r := ⟨le_rfl,by linarith⟩
  have vp : r∈Icc (-r) r := ⟨by linarith,le_rfl⟩
  have lo : 0<F 0 (-r) := by
    have q := s0.slope_lt_of_hasDerivAt vn v0 (neg_lt_zero.mpr rp) stat
    simp only [slope_def_field,z0,zero_sub,neg_neg] at q
    have ex := (div_lt_iff₀ rp).mp q
    linarith
  have hi : 0<F 0 r := by
    have q := s0.lt_slope_of_hasDerivAt v0 vp rp stat
    simp only [slope_def_field,z0,sub_zero] at q
    have ex := (lt_div_iff₀ rp).mp q
    linarith
  let H := min (F 0 (-r)) (F 0 r)/2
  have Hp : 0<H := by dsimp [H]; exact half_pos (lt_min lo hi)
  have Hl : H<F 0 (-r) := by
    have M := min_le_left (F 0 (-r)) (F 0 r)
    dsimp [H] at Hp ⊢
    linarith
  have Hu : H<F 0 r := by
    have M := min_le_right (F 0 (-r)) (F 0 r)
    dsimp [H] at Hp ⊢
    linarith
  have cl : ContinuousAt (fun a=>F a (-r)) 0 :=
    ContinuousAt.comp (f:=fun a : ℝ => (a,-r)) 
      (temp 0 (-r) (by simpa using rp.le) vn).1.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have cr : ContinuousAt (fun a=>F a r) 0 :=
    ContinuousAt.comp (f:=fun a : ℝ => (a,r)) 
      (temp 0 r (by simpa using rp.le) vp).1.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have J : ∀ᶠ a : ℝ in 𝓝 0, F a 0=0 ∧ F a a=0 ∧ H<F a (-r) ∧ H<F a r := by
    filter_upwards [f0,cl.eventually (Ioi_mem_nhds Hl),cr.eventually (Ioi_mem_nhds Hu)] with a b L R
    exact ⟨b.1,b.2,L,R⟩
  obtain ⟨δ,δp,δm⟩ := Metric.eventually_nhds_iff.mp J
  let A := min r δ/2
  have Ap : 0<A := by dsimp [A]; exact half_pos (lt_min rp δp)
  have Ar : A<r := by dsimp [A]; linarith [min_le_left r δ]
  have Aδ : A<δ := by dsimp [A]; linarith [min_le_right r δ]
  have ar (a : ℝ) (ha : a∈Icc 0 A) : |a|≤r := by rw [abs_of_nonneg ha.1]; exact ha.2.trans Ar.le
  have j (a : ℝ) (ha : a∈Icc 0 A) : F a 0=0 ∧ F a a=0 ∧ H<F a (-r) ∧ H<F a r := by
    apply δm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
    exact ha.2.trans_lt Aδ
  refine ⟨A,r,H,Ap,Ar,Hp,?_,fun a ha=>ss a (ar a ha),?_,?_,?_⟩
  · intro x hx
    exact (temp x.1 x.2 (ar _ hx.1) hx.2).1.continuousAt.continuousWithinAt
  · exact fun a ha=>⟨(j a ha).1,(j a ha).2.1⟩
  · exact fun a ha=>⟨(j a ha).2.2.1.le,(j a ha).2.2.2.le⟩
  · exact fun x hx=>(temp x.1 x.2 (ar _ hx.1) hx.2).2.2
#print axioms seed_real_fold_rectangle_data
end
end LeanSuite.PPTSlot
