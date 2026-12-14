import Suite.PrattResumeLabelDepthPairPrefix
import Suite.PrattResumeLabelDepthAbel
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_depth_pair_replace_inner (u : ℝ) (hu : 0<u) (F G : ℕ→ℂ)
    (z C : ℂ) (hz : 0<z.re) (M : ℝ) (hM : 0≤M)
    (hG : ∀ t∈Icc 0 u,‖star (prattLabelDepthModel G t)-C*(t:ℂ)^z‖≤M) :
    ‖prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ F G -
      (C*z)*(∫ t in (0:ℝ)..u,(t:ℂ)^(z-1)*prattLabelDepthModel F (u-t))‖≤
      M*(∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖) := by
  rw [pratt_label_depth_pair_prefix]
  let P := prattLabelExpPrimeCut u
  let f (q : ℕ) := F q/(((q:ℝ):ℂ)-1)
  let J (q : ℕ) := ((u-Real.log (q:ℝ):ℝ):ℂ)^z
  have hSum : (C*z)*(∫ t in (0:ℝ)..u,(t:ℂ)^(z-1)*prattLabelDepthModel F (u-t)) =
      ∑ q∈P,f q*(C*J q) := by
    rw [mul_assoc,←pratt_label_depth_abel_power F u hu z hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    change C*(f q*J q)=f q*(C*J q)
    ring
  rw [hSum,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hPt (q : ℕ) (hq : q∈P) :
      ‖f q*star (prattLabelDepthModel G (u-Real.log (q:ℝ)))-f q*(C*J q)‖≤M*‖f q‖ := by
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast hp.pos
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast hp.pos
    have hn := (Finset.mem_Icc.mp hq).2
    have hv : Real.log (q:ℝ)≤u :=
      Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans ((Nat.le_floor_iff (Real.exp_pos u).le).mp hn))
    rw [←mul_sub,norm_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (hG _ ⟨sub_nonneg.mpr hv,sub_le_self _ (Real.log_nonneg hq₁)⟩) (norm_nonneg _)
  exact (Finset.sum_le_sum hPt).trans_eq (Finset.mul_sum _ _ _).symm

#print axioms pratt_label_depth_pair_replace_inner
end
end Pratt
