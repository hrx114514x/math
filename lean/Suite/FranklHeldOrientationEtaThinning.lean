import Suite.FranklV22YZEarlyCountCurvature

namespace FranklHeldOrientationEtaThinning
open Real Set
open FranklV22YZEarlyCountCurvature
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def eta (a t : ℝ) := log (1-a*t) / log (1-t)

/-- The source coefficient is at least the curvature ratio at contact. -/
theorem curvature_ratio_at_contact {a t : ℝ} (A : a∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) :
    a*(1-t) ≤ eta a t*(1-a*t) := by
  let k := a*(1-t)/(1-a*t)
  have At : 0<1-a*t := by nlinarith [mul_pos A.1 (sub_pos.mpr T.2),A.2]
  have tl : log (1-t)<0 := log_neg (sub_pos.mpr T.2) (by linarith [T.1])
  let F (x : ℝ) := log (1-a*x)-k*log (1-x)
  have U (x) (hx : x∈Icc 0 t) : 0<1-a*x := by
    nlinarith only [At,mul_nonneg A.1.le (sub_nonneg.mpr hx.2)]
  have V (x) (hx : x∈Icc 0 t) : 0<1-x := by linarith [hx.2,T.2]
  have D (x) (hx : x∈Icc 0 t) :
      HasDerivAt F (-(a/(1-a*x))+k/(1-x)) x := by
    have P := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul a)).log (U x hx).ne'
    have Q := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (V x hx).ne'
    convert P.sub (Q.const_mul k) using 1 <;> simp [F,sub_eq_add_neg,neg_div] <;> ring
  have N (x) (hx : x∈Icc 0 t) : -(a/(1-a*x))+k/(1-x)≤0 := by
    have Q : k/(1-x)≤a/(1-a*x) := by
      apply (div_le_div_iff₀ (V x hx) (U x hx)).2
      dsimp [k]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ At).2
      nlinarith only [mul_nonneg (mul_nonneg A.1.le (sub_nonneg.mpr A.2.le))
        (sub_nonneg.mpr hx.2)]
    linarith only [Q]
  have M : AntitoneOn F (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (D x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(D x ⟨hx.1.le,hx.2.le⟩).deriv]
      exact N x ⟨hx.1.le,hx.2.le⟩
  have B := M (show (0:ℝ)∈Icc 0 t from ⟨le_rfl,T.1.le⟩)
    (show t∈Icc (0:ℝ) t from ⟨T.1.le,le_rfl⟩) T.1.le
  have B' : log (1-a*t)≤k*log (1-t) := by
    dsimp [F] at B
    simp only [mul_zero,sub_zero,log_one,mul_zero,sub_self] at B
    linarith only [B]
  have H : k≤eta a t := (le_div_iff_of_neg tl).2 B'
  exact (div_le_iff₀ At).1 H

def gap (a t x : ℝ) := eta a t * KL x t-KL (a*x) (a*t)

theorem gap_continuous (a t : ℝ) : Continuous (gap a t) := by
  have C (v : ℝ) : Continuous (fun x : ℝ=>KL x v) := by
    have A := Real.continuous_mul_log.sub (continuous_id.mul (continuous_const (y:=log v)))
    have B : Continuous (fun x : ℝ=>1-x) := continuous_const.sub continuous_id
    have D := (Real.continuous_mul_log.sub (continuous_id.mul (continuous_const (y:=log (1-v))))).comp B
    convert A.add D using 1
    funext x
    unfold KL
    simp only [Function.comp_apply,id_eq]
    ring
  unfold gap
  exact (continuous_const.mul (C t)).sub ((C (a*t)).comp (continuous_const.mul continuous_id))

def slope (a t x : ℝ) := eta a t*K₁ 1 0 x t-K₁ a 0 (a*x) (a*t)
def bend (a t x : ℝ) :=
  (eta a t*(1-a*x)-a*(1-x))/(x*(1-x)*(1-a*x))

theorem gap_derivatives {a t x : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (gap a t) (slope a t x) x ∧ HasDerivAt (slope a t) (bend a t x) x := by
  have I (z : ℝ) (Z : z∈Ioo (0:ℝ) 1) : a*z∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos A.1 Z.1,(mul_lt_of_lt_one_right A.1 Z.2).trans A.2⟩
  have P : HasDerivAt (fun y=>a*y) a x := by simpa using (hasDerivAt_id x).const_mul a
  have F := KL_affine_deriv (hasDerivAt_id x) (hasDerivAt_const x t) X T
  have G := KL_affine_deriv P (hasDerivAt_const x (a*t)) (I x X) (I t T)
  refine ⟨(F.const_mul (eta a t)).sub G,?_⟩
  have F' := K₁_affine_deriv (hasDerivAt_id x) (hasDerivAt_const x t) X T
  have G' := K₁_affine_deriv P (hasDerivAt_const x (a*t)) (I x X) (I t T)
  convert (F'.const_mul (eta a t)).sub G' using 1
  unfold K₂ bend
  have x0 := X.1.ne'
  have y0 := (sub_pos.mpr X.2).ne'
  have t0 := T.1.ne'
  have t1 := (sub_pos.mpr T.2).ne'
  have p0 := (I x X).1.ne'
  have p1 := (sub_pos.mpr (I x X).2).ne'
  have q0 := (I t T).1.ne'
  have q1 := (sub_pos.mpr (I t T).2).ne'
  field_simp [x0,y0,t0,t1,p0,p1,q0,q1,A.1.ne']
  <;> ring

theorem gap_zero_zero {a t : ℝ} (T : t∈Ioo (0:ℝ) 1) : gap a t 0=0 := by
  simp only [gap,KL,mul_zero,zero_mul,zero_add,sub_zero,log_one,zero_sub,one_mul,eta]
  have N : log (1-t)≠0 := (log_neg (sub_pos.mpr T.2) (by linarith [T.1])).ne
  field_simp [N] <;> ring

theorem gap_zero_contact (a t : ℝ) : gap a t t=0 := by simp [gap,KL]
theorem slope_zero_contact (a t : ℝ) : slope a t t=0 := by simp [slope,K₁]

/-- Endpoint zeros and a single upward change of curvature. -/
theorem nonneg_of_curvature_change {f s g : ℝ→ℝ} {b t x : ℝ}
    (B : 0≤b) (Bt : b≤t) (T : t∈Ioo (0:ℝ) 1) (X : x∈Icc (0:ℝ) 1)
    (C : ContinuousOn f (Icc (0:ℝ) 1))
    (F : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt f (s y) y)
    (S : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt s (g y) y)
    (L : ∀ y∈Ioo (0:ℝ) b,g y≤0) (R : ∀ y∈Ioo b (1:ℝ),0≤g y)
    (O : f 0=0) (Z : f t=0) (D : s t=0) : 0≤f x := by
  have mono (l r : ℝ) (hl : 0<l) (hr : r<1) (lb : b≤l) : MonotoneOn s (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y Y
      exact (S y ⟨hl.trans_le Y.1,Y.2.trans_lt hr⟩).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro y Y
      exact (S y ⟨hl.trans Y.1,Y.2.trans hr⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y Y
      rw [(S y ⟨hl.trans Y.1,Y.2.trans hr⟩).deriv]
      exact R y ⟨lb.trans_lt Y.1,Y.2.trans hr⟩
  have fb : 0≤f b := by
    have ant : AntitoneOn f (Icc b t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (C.mono (Icc_subset_Icc B T.2.le))
      · rw [interior_Icc]
        intro y Y
        exact (F y ⟨B.trans_lt Y.1,Y.2.trans T.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y Y
        rw [(F y ⟨B.trans_lt Y.1,Y.2.trans T.2⟩).deriv,←D]
        exact mono y t (B.trans_lt Y.1) T.2 Y.1.le ⟨le_rfl,Y.2.le⟩ ⟨Y.2.le,le_rfl⟩ Y.2.le
    rw [←Z]
    exact ant ⟨le_rfl,Bt⟩ ⟨Bt,le_rfl⟩ Bt
  by_cases H : x≤b
  · rcases eq_or_lt_of_le B with E|E
    · have M : x=0 := le_antisymm (H.trans E.symm.le) X.1
      simp [M,O]
    · have CC : ConcaveOn ℝ (Icc 0 b) f := by
        apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=s) (f'':=g)
          (convex_Icc _ _) (C.mono (Icc_subset_Icc le_rfl (Bt.trans T.2.le)))
        · rw [interior_Icc]
          intro y Y
          exact (F y ⟨Y.1,Y.2.trans_le (Bt.trans T.2.le)⟩).hasDerivWithinAt
        · rw [interior_Icc]
          intro y Y
          exact (S y ⟨Y.1,Y.2.trans_le (Bt.trans T.2.le)⟩).hasDerivWithinAt
        · simpa only [interior_Icc] using L
      let w := x/b
      have W0 : 0≤w := div_nonneg X.1 B
      have W1 : w≤1 := (div_le_one E).2 H
      have CH := CC.2 (show (0:ℝ)∈Icc 0 b by exact ⟨le_rfl,B⟩)
        (show b∈Icc 0 b by exact ⟨B,le_rfl⟩)
        (sub_nonneg.mpr W1) W0 (show (1-w)+w=1 by ring)
      have Q : w*b=x := div_mul_cancel₀ _ E.ne'
      simp only [smul_eq_mul,mul_zero,O,zero_add,Q] at CH
      exact (mul_nonneg W0 fb).trans CH
  · by_cases Ht : x≤t
    · have ant : AntitoneOn f (Icc x t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (C.mono (Icc_subset_Icc X.1 T.2.le))
        · rw [interior_Icc]
          intro y Y
          exact (F y ⟨X.1.trans_lt Y.1,Y.2.trans T.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y Y
          rw [(F y ⟨X.1.trans_lt Y.1,Y.2.trans T.2⟩).deriv,←D]
          exact mono y t (X.1.trans_lt Y.1) T.2 ((lt_of_not_ge H).le.trans Y.1.le)
            ⟨le_rfl,Y.2.le⟩ ⟨Y.2.le,le_rfl⟩ Y.2.le
      rw [←Z]
      exact ant ⟨le_rfl,Ht⟩ ⟨Ht,le_rfl⟩ Ht
    · have mt : MonotoneOn f (Icc t 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (C.mono (Icc_subset_Icc T.1.le le_rfl))
        · rw [interior_Icc]
          intro y Y
          exact (F y ⟨T.1.trans Y.1,Y.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y Y
          rw [(F y ⟨T.1.trans Y.1,Y.2⟩).deriv,←D]
          exact mono t y T.1 Y.2 Bt ⟨le_rfl,Y.1.le⟩ ⟨Y.1.le,le_rfl⟩ Y.1.le
      rw [←Z]
      exact mt ⟨le_rfl,T.2.le⟩ ⟨(lt_of_not_ge Ht).le,X.2⟩ (lt_of_not_ge Ht).le

theorem actual_eta_thinning (a t x : ℝ) (A : a∈Ioo (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) 1) (X : x∈Icc (0:ℝ) 1) :
    KL (a*x) (a*t) ≤ eta a t * KL x t := by
  let e := eta a t
  have e1 : e<1 := by
    have L := log_neg (sub_pos.mpr T.2) (show 1-t<1 by linarith [T.1])
    have M := log_lt_log (sub_pos.mpr T.2) (show 1-t<1-a*t by
      nlinarith only [mul_pos (sub_pos.mpr A.2) T.1])
    exact (div_lt_iff_of_neg L).2 (by simpa only [one_mul] using M)
  let d := a*(1-e)
  have d0 : 0<d := mul_pos A.1 (sub_pos.mpr e1)
  let q := (a-e)/d
  let b := max 0 q
  have Q : q*d=a-e := div_mul_cancel₀ _ d0.ne'
  have qt : q≤t := by
    apply (div_le_iff₀ d0).2
    have K := curvature_ratio_at_contact A T
    dsimp only [d]
    change a*(1-t)≤e*(1-a*t) at K
    nlinarith only [K]
  have Bt : b≤t := max_le T.1.le qt
  have B : 0≤b := le_max_left _ _
  have E (y : ℝ) : e*(1-a*y)-a*(1-y)=d*(y-q) := by
    calc
      _ = d*y-(a-e) := by dsimp only [d]; ring
      _ = d*y-d*q := by rw [show d*q=a-e by rw [mul_comm,Q]]
      _ = d*(y-q) := (mul_sub _ _ _).symm
  have P (y : ℝ) (Y : y∈Ioo (0:ℝ) 1) : 0≤y*(1-y)*(1-a*y) := by
    have H : 0<1-a*y := sub_pos.mpr ((mul_lt_of_lt_one_right A.1 Y.2).trans A.2)
    exact (mul_pos (mul_pos Y.1 (sub_pos.mpr Y.2)) H).le
  apply sub_nonneg.mp
  apply nonneg_of_curvature_change B Bt T X (gap_continuous a t).continuousOn
    (fun y Y=>(gap_derivatives A T Y).1) (fun y Y=>(gap_derivatives A T Y).2)
  · intro y Y
    have Yq : y<q := by
      rcases le_or_gt q y with h|h
      · exact False.elim (not_lt_of_ge (show b≤y from max_le Y.1.le h) Y.2)
      · exact h
    unfold bend
    change (e*(1-a*y)-a*(1-y))/(y*(1-y)*(1-a*y))≤0
    rw [E]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos d0.le (sub_nonpos.mpr Yq.le))
      (P y ⟨Y.1,Y.2.trans_le (Bt.trans T.2.le)⟩)
  · intro y Y
    have Qy : q≤y := (le_max_right 0 q).trans Y.1.le
    unfold bend
    change 0≤(e*(1-a*y)-a*(1-y))/(y*(1-y)*(1-a*y))
    rw [E]
    exact div_nonneg (mul_nonneg d0.le (sub_nonneg.mpr Qy)) (P y ⟨B.trans_lt Y.1,Y.2⟩)
  · exact gap_zero_zero T
  · exact gap_zero_contact a t
  · exact slope_zero_contact a t

end
end FranklHeldOrientationEtaThinning
#print axioms FranklHeldOrientationEtaThinning.actual_eta_thinning
