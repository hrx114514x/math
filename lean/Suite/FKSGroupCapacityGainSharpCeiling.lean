import Suite.FKSGroupCapacityGainSharpMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem intersecting_law_total_le_one (ed : E→Finset V)
    (H : ∀ e f,e≠f→¬Disjoint (ed e) (ed f))
    (p : Finset E→ℝ) (hp : Law ed p) :
    (∑ e,marginal p e)≤1 := by
  have hC (m : Finset E) (hm : Matching ed m) : m.card≤1 := by
    by_contra! HH
    obtain ⟨e,he,f,hf,hEF⟩ := Finset.one_lt_card.mp HH
    exact H e f hEF (hm e he f hf hEF)
  have Hmean : (∑ m,p m*(m.card:ℝ))=(∑ e,marginal p e) := by
    simpa only [capacityPrice,Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] using
      (capacity_price_expectation p (fun _ => (1:ℝ)))
  rw [← Hmean,← hp.2.1]
  apply Finset.sum_le_sum
  intro m _
  by_cases H₀ : p m=0
  · simp [H₀]
  · have Hp : 0<p m := lt_of_le_of_ne (hp.1 m) (Ne.symm H₀)
    have HC : (m.card:ℝ)≤1 := by exact_mod_cast hC m (hp.2.2 m Hp)
    simpa using mul_le_mul_of_nonneg_left HC Hp.le

/-- Every common relative improvement on the enlarged plane is
bounded above by 4/k³, regardless of the chosen matching law. -/
theorem enlarged_plane_uniform_relative_gain_ceiling
    (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x) (special : E)
    (p : Finset E→ℝ) (hp : Law (enlargePlaneLine ed special) p)
    (δ : ℝ) (hδ : 0≤δ)
    (hGain : ∀ e,(1+δ)*(discount (enlargePlaneLine ed special e).card*x e)≤marginal p e) :
    δ≤4/(S.k:ℝ)^3 := by
  let L := ∑ e,discount (enlargePlaneLine ed special e).card*x e
  have Hδ := enlarged_plane_deficit_le_rank_cubed ed x S special
  change 1-L≤2/(S.k:ℝ)^3 at Hδ
  have HT : (1+δ)*L≤1 := by
    unfold L
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun e _ => hGain e)).trans
      (intersecting_law_total_le_one _ (enlarged_plane_is_intersecting ed x S special) p hp)
  have hK8 : (8:ℝ)≤(S.k:ℝ)^3 := by
    have HH : 2^3≤S.k^3 := Nat.pow_le_pow_left S.two_le _
    exact_mod_cast HH
  have hPos : 0<(S.k:ℝ)^3 := lt_of_lt_of_le (by norm_num) hK8
  have HD : 2/(S.k:ℝ)^3≤1/2 := by
    apply (div_le_iff₀ hPos).mpr
    linarith only [hK8]
  have hL : (1:ℝ)/2≤L := by linarith only [Hδ,HD]
  have hP := mul_le_mul_of_nonneg_left hL hδ
  have HH : δ*L≤1-L := by nlinarith only [HT]
  have H : δ*(1/2:ℝ)≤2/(S.k:ℝ)^3 := hP.trans (HH.trans Hδ)
  calc
    δ ≤ 2*(2/(S.k:ℝ)^3) := by linarith only [H]
    _ = _ := by ring

#print axioms enlarged_plane_uniform_relative_gain_ceiling
end
end FKS
