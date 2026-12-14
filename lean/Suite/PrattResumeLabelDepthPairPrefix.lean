import Suite.PrattResumeLabelMixedEqualPrime
import Suite.PrattResumeLabelDepthPrimitive
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_depth_pair_prefix (u : ℝ) (F G : ℕ→ℂ) :
    prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ F G =
      ∑ q∈prattLabelExpPrimeCut u,F q/(((q:ℝ):ℂ)-1)*
        star (prattLabelDepthModel G (u-Real.log (q:ℝ))) := by
  let N := ⌊Real.exp u⌋₊
  let P := prattLabelExpPrimeCut u
  let A (q : ℕ) := F q/(((q:ℝ):ℂ)-1)
  let B (q : ℕ) := G q/(((q:ℝ):ℂ)-1)
  change (∑ z∈(P×ˢP).filter (fun z=>z.1*z.2≤N),A z.1*star (B z.2))=_
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  have hp := (Finset.mem_filter.mp hq).2
  have hqR : 0<(q:ℝ) := by exact_mod_cast hp.pos
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hp.pos
  have hqLog : Real.log (q:ℝ)≤u := by
    have hh : q≤N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hw : (q:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp hh
    exact Real.exp_le_exp.mp ((Real.exp_log hqR).le.trans hw)
  let v := u-Real.log (q:ℝ)
  let T := prattLabelExpPrimeCut v
  have hCut : P.filter (fun r=>q*r≤N)=T := by
    ext r
    simp only [P,T,prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,
      Nat.le_floor_iff (Real.exp_pos _).le,Nat.cast_mul,N]
    have hTimes : (q:ℝ)*(r:ℝ)≤Real.exp u ↔ (r:ℝ)≤Real.exp v := by
      dsimp only [v]
      rw [Real.exp_sub,Real.exp_log hqR,le_div_iff₀ hqR,mul_comm (q:ℝ)]
    have hv : v≤u := by
      dsimp [v]
      linarith [Real.log_nonneg hq1]
    have hh := Real.exp_le_exp.mpr hv
    rw [hTimes]
    constructor
    · tauto
    · exact fun ⟨h,hp⟩=>⟨⟨⟨h.1,h.2.trans hh⟩,hp⟩,h.2⟩
  rw [←Finset.sum_filter,hCut]
  unfold prattLabelDepthModel
  rw [star_sum,Finset.mul_sum]

#print axioms pratt_label_depth_pair_prefix
end
end Pratt
