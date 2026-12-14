import Suite.FranklV22YZExteriorHeldOrientationOneLargeJet
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FranklV22YZExteriorHistoricalSeed
open Real Set Filter
open scoped Topology

noncomputable def heldPhiSlope (q p : ℝ) := (q-1)*(log p+1)+(log (1-p)+1)
noncomputable def heldPhiCurvature (q p : ℝ) := (q-1)/p-1/(1-p)
noncomputable def heldPhiTurn (q : ℝ) := (q-1)/q

theorem held_phi_slope_deriv (q p : ℝ) (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (heldPhiSlope q) (heldPhiCurvature q p) p := by
  have A := ((hasDerivAt_log P.1.ne').add_const 1).const_mul (q-1)
  have B := ((hasDerivAt_log (sub_pos.mpr P.2).ne').comp p
    ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p))).add_const 1
  convert A.add B using 1
  simp [heldPhiCurvature,div_eq_mul_inv]
  ring

theorem held_phi_curvature_neg (q p : ℝ) (Q : 1<q) (P : p∈Ioo (0:ℝ) 1)
    (L : heldPhiTurn q < p) : heldPhiCurvature q p<0 := by
  have A : q-1<p*q := (div_lt_iff₀ (by linarith)).1 L
  unfold heldPhiCurvature
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ P.1 (sub_pos.mpr P.2)).2
  nlinarith only [A]

theorem held_phi_strict_slope_left (q : ℝ) (Q : 1<q) :
    StrictMonoOn (heldPhiSlope q) (Ioc 0 (heldPhiTurn q)) := by
  have A : heldPhiTurn q<1 := by
    unfold heldPhiTurn
    exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro z Z
    exact (held_phi_slope_deriv q z ⟨Z.1,Z.2.trans_lt A⟩).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro z Z
    have B : z<1 := Z.2.trans A
    rw [(held_phi_slope_deriv q z ⟨Z.1,B⟩).deriv]
    have E : z*q<q-1 := (lt_div_iff₀ (by linarith)).1 Z.2
    unfold heldPhiCurvature
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ (sub_pos.mpr B) Z.1).2
    nlinarith only [E]

theorem held_interior_pair_stationary (q a b : ℝ) (A : a∈Ioo (0:ℝ) 1)
    (B : b∈Ioo (0:ℝ) 1)
    (M : IsLocalMin (fun t=>heldOrientationPhi q (a+t)+heldOrientationPhi q (b-t)) 0) :
    heldPhiSlope q a=heldPhiSlope q b := by
  have AU : HasDerivAt (heldOrientationPhi q) (heldPhiSlope q a) (a+id (0:ℝ)) := by
    simpa [heldPhiSlope] using held_phi_deriv q a A
  have BU : HasDerivAt (heldOrientationPhi q) (heldPhiSlope q b) (b-id (0:ℝ)) := by
    simpa [heldPhiSlope] using held_phi_deriv q b B
  have D : HasDerivAt (fun t=>heldOrientationPhi q (a+t)+heldOrientationPhi q (b-t))
      (heldPhiSlope q a-heldPhiSlope q b) 0 := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (AU.comp 0 ((hasDerivAt_const 0 a).add (hasDerivAt_id 0))).add
        (BU.comp 0 ((hasDerivAt_const 0 b).sub (hasDerivAt_id 0)))
  exact sub_eq_zero.mp (D.deriv.symm.trans M.deriv_eq_zero)

theorem held_two_large_not_locally_minimal (q a b : ℝ) (Q : 1<q)
    (A : a∈Ioo (0:ℝ) 1) (B : b∈Ioo (0:ℝ) 1)
    (AL : heldPhiTurn q<a) (BL : heldPhiTurn q<b) :
    ¬IsLocalMin (fun t=>heldOrientationPhi q (a+t)+heldOrientationPhi q (b-t)) 0 := by
  intro M
  let f := fun t=>heldOrientationPhi q (a+t)+heldOrientationPhi q (b-t)
  let g := fun t=>heldPhiSlope q (a+t)-heldPhiSlope q (b-t)
  have S := held_interior_pair_stationary q a b A B M
  have Op (t : ℝ) (At : a+t∈Ioo (0:ℝ) 1) (Bt : b-t∈Ioo (0:ℝ) 1) :
      HasDerivAt f (g t) t := by
    simpa [f,g,heldPhiSlope,Function.comp_def,sub_eq_add_neg] using
      ((held_phi_deriv q (a+t) At).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))).add
        ((held_phi_deriv q (b-t) Bt).comp t ((hasDerivAt_const t b).sub (hasDerivAt_id t)))
  have Og (t : ℝ) (At : a+t∈Ioo (0:ℝ) 1) (Bt : b-t∈Ioo (0:ℝ) 1) :
      HasDerivAt g (heldPhiCurvature q (a+t)+heldPhiCurvature q (b-t)) t := by
    simpa [g,Function.comp_def,sub_eq_add_neg] using
      ((held_phi_slope_deriv q (a+t) At).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))).sub
        ((held_phi_slope_deriv q (b-t) Bt).comp t ((hasDerivAt_const t b).sub (hasDerivAt_id t)))
  have Up : ∀ᶠ t : ℝ in 𝓝 0, f 0≤f t := M
  obtain ⟨e,EP,EB⟩ := Metric.mem_nhds_iff.mp Up
  let δ := min e (min (1-a) (b-heldPhiTurn q))/2
  have δ0 : 0<δ := div_pos (lt_min EP (lt_min (sub_pos.mpr A.2) (sub_pos.mpr BL))) (by norm_num)
  have δe : δ<e := by
    have B := min_le_left e (min (1-a) (b-heldPhiTurn q))
    dsimp [δ]; linarith
  have δa : δ<1-a := by
    have B := (min_le_right e (min (1-a) (b-heldPhiTurn q))).trans (min_le_left _ _)
    dsimp [δ]; linarith [A.2]
  have δb : δ<b-heldPhiTurn q := by
    have B := (min_le_right e (min (1-a) (b-heldPhiTurn q))).trans (min_le_right (1-a) _)
    dsimp [δ]; linarith
  have Z0 : 0<heldPhiTurn q := div_pos (by linarith) (by linarith)
  have TA (t) (T : t∈Icc 0 δ) : a+t∈Ioo (0:ℝ) 1 :=
    ⟨by linarith [A.1,T.1],by linarith [T.2]⟩
  have TB (t) (T : t∈Icc 0 δ) : b-t∈Ioo (0:ℝ) 1 :=
    ⟨by linarith [T.2],by linarith [B.2,T.1]⟩
  have G : StrictAntiOn g (Icc 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t T
      exact (Og t (TA t T) (TB t T)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t T
      have T' : t∈Icc 0 δ := ⟨T.1.le,T.2.le⟩
      rw [(Og t (TA t T') (TB t T')).deriv]
      exact add_neg (held_phi_curvature_neg q _ Q (TA t T') (by linarith [T.1]))
        (held_phi_curvature_neg q _ Q (TB t T') (by linarith [T.2]))
  have F : StrictAntiOn f (Icc 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t T
      exact (Op t (TA t T) (TB t T)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t T
      have T' : t∈Icc 0 δ := ⟨T.1.le,T.2.le⟩
      rw [(Op t (TA t T') (TB t T')).deriv]
      have V := G ⟨le_rfl,δ0.le⟩ T' T.1
      simpa [g,S] using V
  have FF := F ⟨le_rfl,δ0.le⟩ ⟨δ0.le,le_rfl⟩ δ0
  have Ball : δ∈Metric.ball (0:ℝ) e := by simpa [Real.dist_eq,abs_of_pos δ0] using δe
  exact (not_lt_of_ge (EB Ball)) FF

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.held_two_large_not_locally_minimal
