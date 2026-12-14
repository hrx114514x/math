import Suite.FranklV22YZStoppedInterior
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas
import Suite.FranklV22YZStoppedGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
namespace FranklV22YZStoppedInterior
open Set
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
end FranklV22YZStoppedInterior
#print axioms FranklV22YZStoppedInterior.fit_local_inverse
#print axioms FranklV22YZStoppedInterior.fitInv_hasDerivAt
#print axioms FranklV22YZStoppedInterior.fitInv_continuousOn
