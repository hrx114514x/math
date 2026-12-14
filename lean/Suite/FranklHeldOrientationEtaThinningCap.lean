import Suite.FranklHeldOrientationEtaThinningSource

namespace FranklHeldOrientationEtaThinning
open Real Set
noncomputable section
set_option maxHeartbeats 2000000

theorem eta_antitone_in_reference {a l r : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (L : l∈Ioo (0:ℝ) 1) (R : r∈Ioo (0:ℝ) 1) (lr : l≤r) :
    eta a r ≤ eta a l := by
  have D (x) (X : x∈Ioo (0:ℝ) 1) :
      HasDerivAt (eta a)
        ((-a/(1-a*x)*log (1-x)+log (1-a*x)/(1-x))/(log (1-x))^2) x := by
    have C : 0<1-a*x := sub_pos.mpr ((mul_lt_of_lt_one_right A.1 X.2).trans A.2)
    have P := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul a)).log C.ne'
    have Q := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (sub_pos.mpr X.2).ne'
    have N : log (1-x)<0 := log_neg (sub_pos.mpr X.2) (by linarith [X.1])
    convert P.div Q N.ne using 1
    simp only [zero_sub,neg_div,sub_neg_eq_add,id_eq]
    ring
  have S (x) (X : x∈Ioo (0:ℝ) 1) :
      (-a/(1-a*x)*log (1-x)+log (1-a*x)/(1-x))/(log (1-x))^2≤0 := by
    have C : 0<1-a*x := sub_pos.mpr ((mul_lt_of_lt_one_right A.1 X.2).trans A.2)
    have X1 : 0<1-x := sub_pos.mpr X.2
    have N : log (1-x)<0 := log_neg X1 (by linarith [X.1])
    have K := curvature_ratio_at_contact A X
    have J : a/(1-a*x)≤eta a x/(1-x) := (div_le_div_iff₀ C X1).2 K
    have F : eta a x*log (1-x)=log (1-a*x) := div_mul_cancel₀ _ N.ne
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [←F]
    have E : -a/(1-a*x)*log (1-x)+(eta a x*log (1-x))/(1-x)=
        (eta a x/(1-x)-a/(1-a*x))*log (1-x) := by ring
    rw [E]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr J) N.le
  have D' (x) (X : x∈Icc l r) : x∈Ioo (0:ℝ) 1 :=
    ⟨L.1.trans_le X.1,X.2.trans_lt R.2⟩
  have Am : AntitoneOn (eta a) (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x X=>(D x (D' x X)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x X=>(D x (D' x ⟨X.1.le,X.2.le⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x X
      have B := D' x ⟨X.1.le,X.2.le⟩
      rw [(D x B).deriv]
      exact S x B
  exact Am ⟨le_rfl,lr⟩ ⟨lr,le_rfl⟩ lr

theorem eta_monotone_in_rate {a b t : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (B : b∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) (ab : a≤b) :
    eta a t≤eta b t := by
  have N : log (1-t)<0 := log_neg (sub_pos.mpr T.2) (by linarith [T.1])
  have k : 0<1-b*t := sub_pos.mpr ((mul_lt_of_lt_one_right B.1 T.2).trans B.2)
  have E := log_le_log k (sub_le_sub_left (mul_le_mul_of_nonneg_right ab T.1.le) 1)
  unfold eta
  apply (le_div_iff_of_neg N).2
  rwa [div_mul_cancel₀ _ N.ne]

theorem eta_at_quarter_three_quarters :
    eta (1/4) (3/4)<(3/20:ℝ) := by
  have Z : log (1/4:ℝ)<0 := log_neg (by norm_num) (by norm_num)
  have R : (1/4:ℝ)^3 < (13/16:ℝ)^20 := by norm_num
  have L := log_lt_log (by norm_num : 0<(1/4:ℝ)^3) R
  rw [log_pow,log_pow] at L
  unfold eta
  rw [show (1:ℝ)-1/4* (3/4)=13/16 by norm_num,show (1:ℝ)-3/4=1/4 by norm_num]
  apply (div_lt_iff_of_neg Z).2
  norm_num at L
  linarith only [L]

theorem actual_eta_below_three_twentieths {j : ℕ} (J : j=2∨j=3)
    {p : ℝ} (P : p∈Ioo (0:ℝ) 1) (hp : p≤2/5) :
    eta (sourceThinning j) (positiveCountOne p)<(3/20:ℝ) := by
  have PIE := positive_count_one_inside P
  have PR : (3/4:ℝ)≤positiveCountOne p := by
    rw [positive_count_one_closed_form P]
    apply (le_div_iff₀ (show 0<2-p by linarith [P.2])).2
    linarith only [hp]
  have A (x : ℝ) (E : x=3/4) : x∈Ioo (0:ℝ) 1 := by rw [E]; norm_num
  have Rate : sourceThinning j∈Ioo (0:ℝ) 1 ∧ sourceThinning j≤1/4 := by
    rcases J with rfl|rfl <;> norm_num [sourceThinning]
  have L := eta_antitone_in_reference Rate.1 (A _ rfl) PIE PR
  have M := eta_monotone_in_rate Rate.1 (by norm_num : (1/4:ℝ)∈Ioo 0 1) (A _ rfl) Rate.2
  exact (L.trans M).trans_lt eta_at_quarter_three_quarters

end
end FranklHeldOrientationEtaThinning
#print axioms FranklHeldOrientationEtaThinning.actual_eta_below_three_twentieths
