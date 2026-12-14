import Suite.PPTV22StrictRational
import Suite.PPTV22DiamondBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

/-- Section 5 main theorem. The strict diamond target is witnessed
by a strictly smaller bound in the all-reference projective
trace-norm formulation of diamond distance. -/
theorem exact_rational_bistochastic_PPT_index_near_depolarization (m : ℕ) (η : ℝ) (hp : 0<η) :
    ∃ K : Type, ∃ f : Fintype K, ∃ d : DecidableEq K,
    ∃ T : Mat K→ₗ[ℂ]Mat K,
    T 1=1 ∧ (∀ Z,(T Z).trace=Z.trace) ∧ (J T).PosDef ∧ RationalPPTLink (J T) ∧
      (∀ n, productSeparable (J (iterPositive T n)) ↔ m<n) ∧
      ∃ b : ℝ, b<η ∧ ProjectiveDiamondLE (T-depolarizeMap) b := by
  obtain ⟨t,t0,tt⟩ := exists_rat_btwn (show (0:ℝ)<min 1 (η/2) by apply lt_min <;> positivity)
  have tR1 : (t:ℝ)<1 := tt.trans_le (min_le_left _ _)
  have tR0' : 0<t := by exact_mod_cast t0
  have t1 : t<1 := by exact_mod_cast tR1
  obtain ⟨K,f,d,P,pu,pt,pc,tu,tt',tp,tc,pow⟩ := arbitrary_exact_strict_PPT_depolarized m t tR0' t1
  letI := f
  letI := d
  let T : Mat K→ₗ[ℂ]Mat K := (t:ℂ)•P+(1-(t:ℂ))•depolarizeMap
  refine ⟨K,f,d,T,tu,tt',tp,tc,pow,2*(t:ℝ), by linarith [tt.trans_le (min_le_right _ _)],?_⟩
  have hD : ∀ Z : Mat K,(depolarizeMap Z).trace=Z.trace := by
    intro Z
    by_cases h : Fintype.card K=0
    · have hE : IsEmpty K := Fintype.card_eq_zero_iff.mp h
      simp [Matrix.trace,Finset.univ_eq_empty_iff.mpr hE]
    · exact by simp [depolarizeMap_apply,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
        mul_assoc,mul_left_comm,show (Fintype.card K:ℂ)≠0 by exact_mod_cast h]
  have e : T-depolarizeMap=((t:ℝ):ℂ)•(P-depolarizeMap) := by
    dsimp [T]
    push_cast
    module
  rw [e]
  exact channel_difference_projectiveDiamond P depolarizeMap pc.1 (depolarize_choi_rational_ppt : RationalPPTLink (J (depolarizeMap : Mat K→ₗ[ℂ]Mat K))).1 pt hD _ t0

#print axioms exact_rational_bistochastic_PPT_index_near_depolarization
end
end LeanSuite.PPTSlot
