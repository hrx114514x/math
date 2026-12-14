import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace FranklV22YZLateSingleCrossing
open Real Set Filter
open scoped Topology

private theorem strict_chord {P : ℝ→ℝ} {x y z : ℝ} (C : StrictConcaveOn ℝ (Ioi 0) P)
    (x0 : 0<x) (xy : x<y) (yz : y<z) :
    ((z-y)/(z-x))*P x+((y-x)/(z-x))*P z<P y := by
  have d : 0<z-x := sub_pos.mpr (xy.trans yz)
  have W : (z-y)/(z-x)+(y-x)/(z-x)=1 := by field_simp [d.ne'] <;> ring
  have K := C.2 (show x∈Ioi 0 from x0) (show z∈Ioi 0 from x0.trans (xy.trans yz))
    (xy.trans yz).ne (div_pos (sub_pos.mpr yz) d) (div_pos (sub_pos.mpr xy) d) W
  simp only [smul_eq_mul] at K
  have J : ((z-y)/(z-x))*x+((y-x)/(z-x))*z=y := by field_simp [d.ne'] <;> ring
  rwa [J] at K

private theorem decreasing_on {F D : ℝ→ℝ} {l r : ℝ} (lr : l≤r)
    (F' : ∀ x,HasDerivAt F (D x) x) (S : ∀ x∈Ioo l r,D x≤0) : F r≤F l := by
  rcases eq_or_lt_of_le lr with rfl | H
  · exact le_rfl
  obtain ⟨t,ht,Et⟩ := exists_deriv_eq_slope F H
    (fun x _ => (F' x).continuousAt.continuousWithinAt)
    (fun x _ => (F' x).differentiableAt.differentiableWithinAt)
  rw [(F' t).deriv] at Et
  have N := S t ht
  rw [Et] at N
  exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr H)).1 N)

theorem actual_gibbs_envelope_from_strict_crossing
    (F D P U W : ℝ→ℝ)
    (C : StrictConcaveOn ℝ (Ioi 0) P) (uM : StrictMono U) (uP : ∀ x,0<U x)
    (hD : ∀ t,HasDerivAt F (D t) t) (hW : ∀ t,0<W t)
    (hS : ∀ t,D t=W t*P (U t)) (hF0 : F 0=0) (hP0 : P (U 0)=0)
    (L : Tendsto F atTop (𝓝 0)) : ∀ t,0≤F t := by
  have sign (x : ℝ) (h : P (U x)≤0) : D x≤0 := by
    rw [hS]
    exact mul_nonpos_of_nonneg_of_nonpos (hW x).le h
  have later (x : ℝ) (n : 0<x) (N : P (U x)<0) {y : ℝ} (xy : x<y) : P (U y)<0 := by
    have Z := strict_chord C (uP 0) (uM n) (uM xy)
    rw [hP0, mul_zero,zero_add] at Z
    by_contra! H
    have W0 := mul_nonneg (div_nonneg (sub_nonneg.mpr (uM n).le)
      (sub_nonneg.mpr (uM (n.trans xy)).le)) H
    exact (not_lt_of_ge (N.le.trans W0)) Z
  have right_good : ∀ t≥(0:ℝ),0≤F t := by
    intro t ht
    by_contra! neg
    have teq : t≠0 := by intro E; rw [E,hF0] at neg; exact (lt_irrefl 0) neg
    have tp : 0<t := lt_of_le_of_ne ht (Ne.symm teq)
    obtain ⟨x,hx,EX⟩ := exists_deriv_eq_slope F tp
      (fun u _ => (hD u).continuousAt.continuousWithinAt)
      (fun u _ => (hD u).differentiableAt.differentiableWithinAt)
    rw [(hD x).deriv,hF0,sub_zero,sub_zero] at EX
    have Dx : D x<0 := by rw [EX]; exact div_neg_of_neg_of_pos neg tp
    have PX : P (U x)<0 := by
      rw [hS] at Dx
      by_contra! H
      exact (not_lt_of_ge (mul_nonneg (hW x).le H)) Dx
    have B : ∀ y≥t,F y≤F t := fun y hy =>
      decreasing_on hy hD fun u hu=>sign u (later x hx.1 PX (hx.2.trans hu.1)).le
    have N : (0:ℝ)≤F t := le_of_tendsto_of_tendsto L tendsto_const_nhds
      ((eventually_ge_atTop t).mono fun y hy=>B y hy)
    exact (not_lt_of_ge N) neg
  have some_pos : ∃ t,0<t ∧ 0<P (U t) := by
    by_contra! h
    have E : ∀ t≥(0:ℝ),F t=0 := by
      intro t ht
      have N := decreasing_on ht hD (fun x hx=>sign x (h x hx.1))
      rw [hF0] at N
      exact le_antisymm N (right_good t ht)
    have D0 (t : ℝ) (ht : 0<t) : P (U t)=0 := by
      have EF : F =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx=>E x (le_of_lt hx)
      have DF := (hD t).congr_of_eventuallyEq EF.symm
      have H : D t=0 := DF.unique (hasDerivAt_const t 0)
      rw [hS] at H
      exact (mul_eq_zero.mp H).resolve_left (hW t).ne'
    have K := strict_chord C (uP 0) (uM (by norm_num : (0:ℝ)<1)) (uM (by norm_num : (1:ℝ)<2))
    rw [hP0,D0 1 (by norm_num),D0 2 (by norm_num),mul_zero,mul_zero,add_zero] at K
    exact (lt_irrefl 0) K
  intro t
  rcases le_total 0 t with H|H
  · exact right_good t H
  · obtain ⟨v,vp,Hv⟩ := some_pos
    have N : F 0≤F t := decreasing_on H hD (by
      intro x hx
      have Hx := strict_chord C (uP x) (uM hx.2) (uM vp)
      rw [hP0] at Hx
      apply sign x
      by_contra! J
      have A : 0≤(U v-U 0)/(U v-U x) := div_nonneg
        (sub_nonneg.mpr (uM vp).le) (sub_nonneg.mpr (uM (hx.2.trans vp)).le)
      have B : 0<(U 0-U x)/(U v-U x) := div_pos
        (sub_pos.mpr (uM hx.2)) (sub_pos.mpr (uM (hx.2.trans vp)))
      exact (not_lt_of_ge (add_nonneg (mul_nonneg A J.le) (mul_nonneg B.le Hv.le))) Hx)
    simpa only [hF0] using N

end FranklV22YZLateSingleCrossing
#print axioms FranklV22YZLateSingleCrossing.actual_gibbs_envelope_from_strict_crossing
